import OMAStatements.S_mo_455578

namespace OMA.S_mo_455578.Proof

open scoped TensorProduct TensorPower
open OMA.S_mo_455578

/-! ### Section 1: Nilpotent exponential and logarithm over a `ℚ`-algebra -/

private noncomputable def expPoly (m : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range m, Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j

private noncomputable def logPoly (m : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (m - 1),
    Polynomial.C ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * Polynomial.X ^ (j + 1)

private lemma coeff_expPoly (m j : ℕ) :
    (expPoly m).coeff j = if j < m then (j.factorial : ℚ)⁻¹ else 0 := by
  unfold expPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range m) j]
  simp

private lemma coeff_logPoly (m j : ℕ) :
    (logPoly m).coeff j =
      if 1 ≤ j ∧ j < m then (-1 : ℚ) ^ (j - 1) / (j : ℚ) else 0 := by
  unfold logPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  cases j with
  | zero =>
    simp
  | succ k =>
    have hsum :
        (∑ x ∈ Finset.range (m - 1),
          if k + 1 = x + 1 then (-1 : ℚ) ^ x / ((x + 1 : ℕ) : ℚ) else 0) =
        ∑ x ∈ Finset.range (m - 1),
          if k = x then (-1 : ℚ) ^ x / ((x + 1 : ℕ) : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [hsum, Finset.sum_ite_eq (Finset.range (m - 1)) k]
    by_cases hk : k < m - 1
    · have h1 : 1 ≤ k + 1 ∧ k + 1 < m := by omega
      simp [hk, h1]
    · have h1 : ¬ (k + 1 < m) := by omega
      simp [hk, h1]

private lemma derivative_expPoly (m : ℕ) :
    Polynomial.derivative (expPoly m) = expPoly (m - 1) := by
  ext j
  rw [Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly]
  by_cases hj : j < m - 1
  · have hj1 : j + 1 < m := by omega
    simp only [hj, hj1, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    push_cast
    rw [mul_assoc, inv_mul_cancel₀ (by positivity : ((j : ℚ) + 1) ≠ 0), mul_one]
  · have hj1 : ¬ (j + 1 < m) := by omega
    simp [hj, hj1]

private lemma one_add_X_mul_derivative_logPoly (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j < m - 1) :
    ((1 + Polynomial.X) * Polynomial.derivative (logPoly m)).coeff j =
      (1 : Polynomial ℚ).coeff j := by
  have hdl : ∀ k, (Polynomial.derivative (logPoly m)).coeff k =
      if k < m - 1 then (-1 : ℚ) ^ k else 0 := by
    intro k
    rw [Polynomial.coeff_derivative, coeff_logPoly]
    by_cases hk : k < m - 1
    · have hk1 : 1 ≤ k + 1 ∧ k + 1 < m := by omega
      rw [if_pos hk1, if_pos hk, Nat.add_sub_cancel]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity : ((k : ℚ) + 1) ≠ 0)]
    · have hk1 : ¬ (1 ≤ k + 1 ∧ k + 1 < m) := by omega
      rw [if_neg hk1, if_neg hk, zero_mul]
  rw [add_mul, one_mul, Polynomial.coeff_add, hdl]
  cases j with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    simp [hj]
  | succ k =>
    rw [Polynomial.coeff_X_mul, hdl]
    have hk : k < m - 1 := by omega
    simp [hj, hk, pow_succ, Polynomial.coeff_one]

private lemma coeff_comp_eq_zero_of_lt {P Q : Polynomial ℚ} (hQ0 : Q.coeff 0 = 0)
    {r : ℕ} (hP : ∀ j < r, P.coeff j = 0) :
    ∀ j < r, (P.comp Q).coeff j = 0 := by
  have hQpow : ∀ i j, j < i → (Q ^ i).coeff j = 0 := by
    intro i
    induction i with
    | zero => intro j hj; omega
    | succ i ih =>
      intro j hj
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hQ0, mul_zero]
      · rw [ih p.1 (by omega), zero_mul]
  intro j hj
  change (P.eval₂ Polynomial.C Q).coeff j = 0
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i < r
  · rw [hP i hi, map_zero, zero_mul, Polynomial.coeff_zero]
  · rw [Polynomial.coeff_C_mul, hQpow i j (by omega), mul_zero]

private lemma coeff_comp_congr_lt {P₁ P₂ Q : Polynomial ℚ} (hQ0 : Q.coeff 0 = 0)
    {r : ℕ} (hP : ∀ j < r, P₁.coeff j = P₂.coeff j) :
    ∀ j < r, (P₁.comp Q).coeff j = (P₂.comp Q).coeff j := by
  intro j hj
  have hsub : ((P₁ - P₂).comp Q).coeff j = 0 :=
    coeff_comp_eq_zero_of_lt hQ0 (fun i hi => by rw [Polynomial.coeff_sub, hP i hi, sub_self]) j hj
  rw [Polynomial.sub_comp, Polynomial.coeff_sub] at hsub
  exact sub_eq_zero.mp hsub

private lemma coeff_mul_congr_lt {A₁ A₂ B₁ B₂ : Polynomial ℚ} {r : ℕ}
    (hA : ∀ j < r, A₁.coeff j = A₂.coeff j) (hB : ∀ j < r, B₁.coeff j = B₂.coeff j) :
    ∀ j < r, (A₁ * B₁).coeff j = (A₂ * B₂).coeff j := by
  intro j hj
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private lemma expPoly_comp_logPoly_coeff (m : ℕ) (hm : 1 ≤ m) :
    ∀ k < m, ((expPoly m).comp (logPoly m)).coeff k = (1 + Polynomial.X).coeff k := by
  set R : Polynomial ℚ := (expPoly m).comp (logPoly m)
  have hlog0 : (logPoly m).coeff 0 = 0 := by rw [coeff_logPoly]; simp
  have hR0 : R.coeff 0 = 1 := by
    have : R.eval 0 = 1 := by
      simp only [R, Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, hlog0]
      rw [coeff_expPoly]
      simp [show 0 < m by omega]
    rw [Polynomial.coeff_zero_eq_eval_zero, this]
  have hdiff : ∀ j < m - 1, ((1 + Polynomial.X) * Polynomial.derivative R).coeff j = R.coeff j := by
    intro j hj
    have hder : Polynomial.derivative R =
        ((Polynomial.derivative (expPoly m)).comp (logPoly m)) *
          Polynomial.derivative (logPoly m) := by
      rw [Polynomial.derivative_comp, mul_comm]
    rw [hder, mul_left_comm]
    have h1 : ∀ i < m - 1,
        ((Polynomial.derivative (expPoly m)).comp (logPoly m)).coeff i = R.coeff i := by
      refine coeff_comp_congr_lt hlog0 (fun i hi => ?_)
      rw [derivative_expPoly, coeff_expPoly, coeff_expPoly]
      have hi' : i < m := by omega
      simp [hi, hi']
    have h2 := coeff_mul_congr_lt h1 (one_add_X_mul_derivative_logPoly m hm) j hj
    rw [h2, mul_one]
  have hrec : ∀ j < m - 1,
      ((j + 1 : ℕ) : ℚ) * R.coeff (j + 1) = (1 - (j : ℚ)) * R.coeff j := by
    intro j hj
    have h := hdiff j hj
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero] at h
      simp only [Nat.cast_zero, zero_add, mul_one, add_zero, sub_zero, one_mul, Nat.cast_one] at h ⊢
      exact h
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
      push_cast at h ⊢
      linarith
  have hR1 : ∀ h1 : 1 < m, R.coeff 1 = 1 := by
    intro h1
    have h := hrec 0 (by omega)
    simp only [zero_add, Nat.cast_zero, sub_zero, one_mul, Nat.cast_one, hR0] at h
    exact h
  have hRge2 : ∀ k, 2 ≤ k → k < m → R.coeff k = 0 := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk2 hkm
      have h := hrec k (by omega)
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.cast_one, sub_self, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hne
      · have h0 : R.coeff k = 0 := ih (by omega) (by omega)
        rw [h0, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hne
  intro k hkm
  match k with
  | 0 => simp [hR0]
  | 1 => simp [hR1 hkm, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  | k + 2 =>
    rw [hRge2 (k + 2) (by omega) hkm]
    simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]

private lemma logPoly_comp_expPoly_sub_one_coeff (m : ℕ) (hm : 1 ≤ m) :
    ∀ k < m, ((logPoly m).comp (expPoly m - 1)).coeff k = Polynomial.X.coeff k := by
  set E : Polynomial ℚ := expPoly m
  set S : Polynomial ℚ := (logPoly m).comp (E - 1)
  have hE0 : E.coeff 0 = 1 := by rw [coeff_expPoly]; simp [show 0 < m by omega]
  have hEsub0 : (E - 1).coeff 0 = 0 := by rw [Polynomial.coeff_sub, hE0, Polynomial.coeff_one_zero, sub_self]
  have hS0 : S.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [S, Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, hEsub0]
    rw [coeff_logPoly]
    simp
  have hmul : ∀ j < m - 1, (E * (Polynomial.derivative S - 1)).coeff j = 0 := by
    intro j hj
    rw [mul_sub, mul_one, Polynomial.coeff_sub]
    have hderS : Polynomial.derivative S =
        ((Polynomial.derivative (logPoly m)).comp (E - 1)) * Polynomial.derivative E := by
      have h := Polynomial.derivative_comp (p := logPoly m) (q := E - 1)
      rw [mul_comm] at h
      simpa [S, Polynomial.derivative_sub, Polynomial.derivative_one] using h
    have hprod : E * Polynomial.derivative S =
        (((1 + Polynomial.X) * Polynomial.derivative (logPoly m)).comp (E - 1)) *
          Polynomial.derivative E := by
      rw [hderS, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
        add_sub_cancel, mul_assoc]
    rw [hprod]
    have h1 : ∀ i < m - 1,
        (((1 + Polynomial.X) * Polynomial.derivative (logPoly m)).comp (E - 1)).coeff i =
          (1 : Polynomial ℚ).coeff i := by
      intro i hi
      rw [coeff_comp_congr_lt hEsub0 (one_add_X_mul_derivative_logPoly m hm) i hi,
        Polynomial.one_comp]
    have h2 : ∀ i < m - 1, (Polynomial.derivative E).coeff i = E.coeff i := by
      intro i hi
      rw [derivative_expPoly, coeff_expPoly, coeff_expPoly]
      have hi' : i < m := by omega
      simp [hi, hi']
    rw [coeff_mul_congr_lt h1 h2 j hj, one_mul, sub_self]
  have hderS_eq : ∀ j < m - 1, (Polynomial.derivative S - 1).coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have h0 := hmul j hj
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
      rw [Finset.sum_range_succ'] at h0
      have hrest : ∑ k ∈ Finset.range j, E.coeff (k + 1) * (Polynomial.derivative S - 1).coeff (j - (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : j - (k + 1) < j := by
          have := Finset.mem_range.mp hk
          omega
        rw [ih _ hlt (by omega), mul_zero]
      rw [hrest, zero_add, Nat.sub_zero, hE0, one_mul] at h0
      exact h0
  intro k hkm
  cases k with
  | zero =>
    simp [hS0]
  | succ j =>
    have h := hderS_eq j (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, sub_eq_zero] at h
    have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one, Polynomial.coeff_one_zero] at h
      simp [h]
    | succ j' =>
      rw [Polynomial.coeff_one] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      have hS := (mul_eq_zero.mp h).resolve_right (by positivity : ((j' + 1 : ℕ) : ℚ) + 1 ≠ 0)
      rw [hS, Polynomial.coeff_X]
      simp

private lemma eval₂_eq_of_coeff_eq_lt {E : Type} [Ring E] (φ : ℚ →+* E) {x : E} {m : ℕ}
    (hx : x ^ m = 0) {P Q : Polynomial ℚ} (h : ∀ k < m, P.coeff k = Q.coeff k) :
    P.eval₂ φ x = Q.eval₂ φ x := by
  have hsub : (P - Q).eval₂ φ x = 0 := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkm : k < m
    · rw [Polynomial.coeff_sub, h k hkm, sub_self, map_zero, zero_mul]
    · have hpow : x ^ k = 0 := by
        have hk : k = m + (k - m) := by omega
        rw [hk, pow_add, hx, zero_mul]
      rw [hpow, mul_zero]
  rw [Polynomial.eval₂_sub] at hsub
  exact sub_eq_zero.mp hsub

private lemma eval₂_comp_central {E : Type} [Ring E] (φ : ℚ →+* E)
    (hcomm : ∀ q y, φ q * y = y * φ q) (P Q : Polynomial ℚ) (x : E) :
    (P.comp Q).eval₂ φ x = P.eval₂ φ (Q.eval₂ φ x) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.eval₂_add, Polynomial.eval₂_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.monomial_comp, Polynomial.eval₂_monomial]
    have hmul : ∀ (R S : Polynomial ℚ), (R * S).eval₂ φ x = R.eval₂ φ x * S.eval₂ φ x := by
      intro R S
      induction R using Polynomial.induction_on' with
      | add r₁ r₂ ir₁ ir₂ =>
        rw [add_mul, Polynomial.eval₂_add, Polynomial.eval₂_add, ir₁, ir₂, add_mul]
      | monomial k c =>
        induction S using Polynomial.induction_on' with
        | add s₁ s₂ is₁ is₂ =>
          rw [mul_add, Polynomial.eval₂_add, Polynomial.eval₂_add, is₁, is₂, mul_add]
        | monomial l d =>
          rw [Polynomial.monomial_mul_monomial, Polynomial.eval₂_monomial,
            Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, pow_add]
          calc φ c * φ d * (x ^ k * x ^ l)
              = φ c * (φ d * x ^ k) * x ^ l := by simp [mul_assoc]
            _ = φ c * (x ^ k * φ d) * x ^ l := by rw [hcomm d (x ^ k)]
            _ = φ c * x ^ k * (φ d * x ^ l) := by simp [mul_assoc]
    have hpow : ∀ k, (Q ^ k).eval₂ φ x = (Q.eval₂ φ x) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
    rw [hmul, Polynomial.eval₂_C, hpow]

private noncomputable def nilExp {E : Type} [Ring E] (φ : ℚ →+* E) (m : ℕ) (x : E) : E :=
  (expPoly m).eval₂ φ x

private noncomputable def nilLog {E : Type} [Ring E] (φ : ℚ →+* E) (m : ℕ) (x : E) : E :=
  (logPoly m).eval₂ φ x

private lemma nilExp_eq_sum {E : Type} [Ring E] (φ : ℚ →+* E) (m : ℕ) (x : E) :
    nilExp φ m x = ∑ j ∈ Finset.range m, φ ((j.factorial : ℚ)⁻¹) * x ^ j := by
  unfold nilExp expPoly
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_monomial]

private lemma nilLog_eq_sum {E : Type} [Ring E] (φ : ℚ →+* E) (m : ℕ) (x : E) :
    nilLog φ m x =
      ∑ j ∈ Finset.range (m - 1), φ ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * x ^ (j + 1) := by
  unfold nilLog logPoly
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_monomial]

private lemma nilExp_nilLog {E : Type} [Ring E] (φ : ℚ →+* E)
    (hcomm : ∀ q y, φ q * y = y * φ q) {m : ℕ} (hm : 1 ≤ m) {x : E} (hx : x ^ m = 0) :
    nilExp φ m (nilLog φ m x) = 1 + x := by
  unfold nilExp nilLog
  rw [← eval₂_comp_central φ hcomm]
  rw [eval₂_eq_of_coeff_eq_lt φ hx (expPoly_comp_logPoly_coeff m hm)]
  simp

private lemma nilLog_nilExp_sub_one {E : Type} [Ring E] (φ : ℚ →+* E)
    (hcomm : ∀ q y, φ q * y = y * φ q) {m : ℕ} (hm : 1 ≤ m) {x : E} (hx : x ^ m = 0) :
    nilLog φ m (nilExp φ m x - 1) = x := by
  unfold nilExp nilLog
  have hsub : (expPoly m).eval₂ φ x - 1 = (expPoly m - 1).eval₂ φ x := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_one]
  rw [hsub, ← eval₂_comp_central φ hcomm]
  rw [eval₂_eq_of_coeff_eq_lt φ hx (logPoly_comp_expPoly_sub_one_coeff m hm)]
  simp

private lemma nilExp_congr_deg {E : Type} [Ring E] (φ : ℚ →+* E) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) {x : E} (hx : x ^ m₁ = 0) :
    nilExp φ m₂ x = nilExp φ m₁ x := by
  unfold nilExp
  refine eval₂_eq_of_coeff_eq_lt φ hx fun k hk => ?_
  rw [coeff_expPoly, coeff_expPoly]
  have hk2 : k < m₂ := by omega
  simp [hk, hk2]

private lemma nilLog_congr_deg {E : Type} [Ring E] (φ : ℚ →+* E) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) {x : E} (hx : x ^ m₁ = 0) :
    nilLog φ m₂ x = nilLog φ m₁ x := by
  unfold nilLog
  refine eval₂_eq_of_coeff_eq_lt φ hx fun k hk => ?_
  rw [coeff_logPoly, coeff_logPoly]
  have hk2 : k < m₂ := by omega
  simp [hk, hk2]

private lemma nilExp_add {E : Type} [Ring E] (φ : ℚ →+* E)
    (hcomm : ∀ q y, φ q * y = y * φ q) {m : ℕ} {x y : E}
    (hxy : Commute x y) (hx : x ^ m = 0) (hy : y ^ m = 0) :
    nilExp φ (2 * m) (x + y) = nilExp φ m x * nilExp φ m y := by
  rw [nilExp_eq_sum, nilExp_eq_sum, nilExp_eq_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hlhs :
      (∑ r ∈ Finset.range (2 * m), φ ((r.factorial : ℚ)⁻¹) * (x + y) ^ r) =
      ∑ r ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (r + 1),
        (φ ((i.factorial : ℚ)⁻¹) * x ^ i) * (φ (((r - i).factorial : ℚ)⁻¹) * y ^ (r - i)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hxy.add_pow r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : ((r.factorial : ℚ)⁻¹) * ((r.choose i : ℕ) : ℚ) =
        ((i.factorial : ℚ)⁻¹) * (((r - i).factorial : ℚ)⁻¹) := by
      have hch : (r.choose i : ℚ) * (i.factorial : ℚ) * ((r - i).factorial : ℚ) =
          (r.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
      have h1 : (r.factorial : ℚ) ≠ 0 := by positivity
      have h2 : (i.factorial : ℚ) ≠ 0 := by positivity
      have h3 : ((r - i).factorial : ℚ) ≠ 0 := by positivity
      have hmul_eq : (r.factorial : ℚ) * ((i.factorial : ℚ)⁻¹ * ((r - i).factorial : ℚ)⁻¹) =
          (r.choose i : ℚ) := by
        rw [← hch]
        calc (r.choose i : ℚ) * (i.factorial : ℚ) * ((r - i).factorial : ℚ) *
              ((i.factorial : ℚ)⁻¹ * ((r - i).factorial : ℚ)⁻¹)
            = (r.choose i : ℚ) * ((i.factorial : ℚ) * (i.factorial : ℚ)⁻¹) *
              (((r - i).factorial : ℚ) * ((r - i).factorial : ℚ)⁻¹) := by ring
          _ = (r.choose i : ℚ) := by rw [mul_inv_cancel₀ h2, mul_inv_cancel₀ h3, mul_one, mul_one]
      rw [← hmul_eq, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
    have hnat : ((r.choose i : ℕ) : E) = φ ((r.choose i : ℕ) : ℚ) := by simp
    calc φ ((r.factorial : ℚ)⁻¹) * (x ^ i * y ^ (r - i) * ↑(r.choose i))
        = φ ((r.factorial : ℚ)⁻¹) * (x ^ i * y ^ (r - i) * φ ((r.choose i : ℕ) : ℚ)) := by rw [hnat]
      _ = φ ((r.factorial : ℚ)⁻¹) * (φ ((r.choose i : ℕ) : ℚ) * (x ^ i * y ^ (r - i))) := by
          rw [← hcomm ((r.choose i : ℕ) : ℚ) (x ^ i * y ^ (r - i))]
      _ = (φ ((r.factorial : ℚ)⁻¹) * φ ((r.choose i : ℕ) : ℚ)) * (x ^ i * y ^ (r - i)) := by
          rw [mul_assoc]
      _ = φ (((r.factorial : ℚ)⁻¹) * ((r.choose i : ℕ) : ℚ)) * (x ^ i * y ^ (r - i)) := by
          rw [map_mul]
      _ = φ (((i.factorial : ℚ)⁻¹) * (((r - i).factorial : ℚ)⁻¹)) * (x ^ i * y ^ (r - i)) := by
          rw [hcoeff]
      _ = φ ((i.factorial : ℚ)⁻¹) * (φ (((r - i).factorial : ℚ)⁻¹) * x ^ i) * y ^ (r - i) := by
          rw [map_mul]; simp [mul_assoc]
      _ = φ ((i.factorial : ℚ)⁻¹) * (x ^ i * φ (((r - i).factorial : ℚ)⁻¹)) * y ^ (r - i) := by
          rw [hcomm (((r - i).factorial : ℚ)⁻¹) (x ^ i)]
      _ = (φ ((i.factorial : ℚ)⁻¹) * x ^ i) * (φ (((r - i).factorial : ℚ)⁻¹) * y ^ (r - i)) := by
          simp [mul_assoc]
  rw [hlhs]
  have hzero : ∀ i j, ¬ (i < m ∧ j < m) →
      (φ ((i.factorial : ℚ)⁻¹) * x ^ i) * (φ ((j.factorial : ℚ)⁻¹) * y ^ j) = 0 := by
    intro i j hij
    by_cases hi : i < m
    · have hj : m ≤ j := by omega
      have hyj : y ^ j = 0 := by rw [show j = m + (j - m) by omega, pow_add, hy, zero_mul]
      simp [hyj]
    · have hxi : x ^ i = 0 := by rw [show i = m + (i - m) by omega, pow_add, hx, zero_mul]
      simp [hxi]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => ⟨p.2, p.1 - p.2⟩)
    (fun p hp hne => ?_)
    (fun p₁ hp₁ _ p₂ hp₂ _ heq => ?_)
    (fun q hq hqne => ?_)
    (fun p _ _ => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    by_contra h
    exact hne (hzero p.2 (p.1 - p.2) h)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.snd heq
    cases p₁; cases p₂; dsimp at h1 h2 hp₁ hp₂
    congr 1; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro hz
      rw [Nat.add_sub_cancel_left] at hz
      exact hqne hz
    · cases q; dsimp; congr 1; omega

private lemma nilLog_mul {E : Type} [Ring E] (φ : ℚ →+* E)
    (hcomm : ∀ q y, φ q * y = y * φ q) {m : ℕ} (hm : 1 ≤ m) {x y : E}
    (hxy : Commute x y) (hx : x ^ m = 0) (hy : y ^ m = 0) :
    nilLog φ (2 * m) ((1 + x) * (1 + y) - 1) = nilLog φ m x + nilLog φ m y := by
  set a : E := nilLog φ m x
  set b : E := nilLog φ m y
  have ha_pow : a ^ m = 0 := by
    have hmul : ∀ z : E, z ^ m = 0 → (nilLog φ m z) ^ m = 0 := by
      intro z hz
      have hfactor : ∃ w : E, nilLog φ m z = z * w ∧ Commute z w := by
        refine ⟨∑ j ∈ Finset.range (m - 1),
            φ ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * z ^ j, ?_, ?_⟩
        · rw [nilLog_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ', ← mul_assoc, hcomm, mul_assoc]
        · refine Commute.sum_right _ _ _ fun j _ => ?_
          exact Commute.mul_right (hcomm _ z).symm (Commute.pow_right rfl j)
      rcases hfactor with ⟨w, hw, hzw⟩
      rw [hw, hzw.mul_pow, hz, zero_mul]
    exact hmul x hx
  have hb_pow : b ^ m = 0 := by
    have hfactor : ∃ w : E, b = y * w ∧ Commute y w := by
      refine ⟨∑ j ∈ Finset.range (m - 1),
          φ ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) * y ^ j, ?_, ?_⟩
      · rw [show b = nilLog φ m y from rfl, nilLog_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', ← mul_assoc, hcomm, mul_assoc]
      · refine Commute.sum_right _ _ _ fun j _ => ?_
        exact Commute.mul_right (hcomm _ y).symm (Commute.pow_right rfl j)
    rcases hfactor with ⟨w, hw, hyw⟩
    rw [hw, hyw.mul_pow, hy, zero_mul]
  have hab : Commute a b := by
    rw [show a = nilLog φ m x from rfl, show b = nilLog φ m y from rfl, nilLog_eq_sum, nilLog_eq_sum]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    refine Commute.mul_left ?_ ?_
    · exact Commute.mul_right (hcomm _ _) (hcomm _ _)
    · exact Commute.mul_right (hcomm _ _).symm (hxy.pow_pow _ _)
  have hab_pow : (a + b) ^ (2 * m) = 0 := by
    rw [hab.add_pow]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases h : i < m
    · have hj : m ≤ 2 * m - i := by omega
      have hbi : b ^ (2 * m - i) = 0 := by
        rw [show 2 * m - i = m + (2 * m - i - m) by omega, pow_add, hb_pow, zero_mul]
      simp [hbi]
    · have hai : a ^ i = 0 := by
        rw [show i = m + (i - m) by omega, pow_add, ha_pow, zero_mul]
      simp [hai]
  have hexp : nilExp φ (2 * m) (a + b) = (1 + x) * (1 + y) := by
    rw [nilExp_add φ hcomm hab ha_pow hb_pow, nilExp_nilLog φ hcomm hm hx,
      nilExp_nilLog φ hcomm hm hy]
  rw [← hexp, nilLog_nilExp_sub_one φ hcomm (by omega) hab_pow]

private def ad {E : Type} [Ring E] (x y : E) : E := x * y - y * x

private lemma ad_iter_eq_sum {E : Type} [Ring E] (x D : E) (r : ℕ) :
    (ad x)^[r] D =
      ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℤ) • (x ^ i * D * (-x) ^ (r - i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold ad
    rw [Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have h1 :
        (∑ i ∈ Finset.range (r + 1), x * ((r.choose i : ℤ) • (x ^ i * D * (-x) ^ (r - i)))) =
        ∑ i ∈ Finset.range (r + 1), (r.choose i : ℤ) • (x ^ (i + 1) * D * (-x) ^ (r - i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ']
    have h2 :
        (∑ i ∈ Finset.range (r + 1), -(((r.choose i : ℤ) • (x ^ i * D * (-x) ^ (r - i))) * x)) =
        ∑ i ∈ Finset.range (r + 1), (r.choose i : ℤ) • (x ^ i * D * (-x) ^ (r - i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, ← smul_neg, ← mul_neg, mul_assoc (x ^ i * D), ← pow_succ]
    rw [h1, h2]
    have hmid :
        (∑ k ∈ Finset.range r, (r.choose k : ℤ) • (x ^ (k + 1) * D * (-x) ^ (r - k))) +
        (∑ k ∈ Finset.range r, (r.choose (k + 1) : ℤ) • (x ^ (k + 1) * D * (-x) ^ (r - (k + 1) + 1))) =
        ∑ k ∈ Finset.range r, ((r + 1).choose (k + 1) : ℤ) • (x ^ (k + 1) * D * (-x) ^ (r - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k < r := Finset.mem_range.mp hk
      have hsub : r - (k + 1) + 1 = r - k := by omega
      rw [hsub, ← add_zsmul, Nat.choose_succ_succ, Nat.cast_add]
    have hre : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℤ) • (x ^ (i + 1) * D * (-x) ^ (r - i))) =
        (∑ k ∈ Finset.range r, (r.choose k : ℤ) • (x ^ (k + 1) * D * (-x) ^ (r - k))) +
          x ^ (r + 1) * D := by
      rw [Finset.sum_range_succ]
      simp
    have hre2 : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℤ) • (x ^ i * D * (-x) ^ (r - i + 1))) =
        D * (-x) ^ (r + 1) +
        (∑ k ∈ Finset.range r, (r.choose (k + 1) : ℤ) • (x ^ (k + 1) * D * (-x) ^ (r - (k + 1) + 1))) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    -- Simpler: use Finset.sum_range_succ directly on the RHS
    have hgoal :
        (∑ i ∈ Finset.range (r + 1 + 1), ((r + 1).choose i : ℤ) • (x ^ i * D * (-x) ^ (r + 1 - i))) =
        D * (-x) ^ (r + 1) +
        (∑ k ∈ Finset.range r, ((r + 1).choose (k + 1) : ℤ) • (x ^ (k + 1) * D * (-x) ^ (r - k))) +
        x ^ (r + 1) * D := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
        Nat.cast_one, one_zsmul, one_mul, mul_one, Nat.succ_sub_succ_eq_sub]
      abel
    rw [hre, hre2, hgoal, ← hmid]
    abel

private lemma nilExp_conj {E : Type} [Ring E] (φ : ℚ →+* E)
    (hcomm : ∀ q y, φ q * y = y * φ q) {m : ℕ} {x : E} (hx : x ^ m = 0) (D : E) :
    nilExp φ m x * D * nilExp φ m (-x) =
      ∑ r ∈ Finset.range (2 * m), φ ((r.factorial : ℚ)⁻¹) * (ad x)^[r] D := by
  have hnx : (-x) ^ m = 0 := by rw [neg_pow, hx, mul_zero]
  rw [nilExp_eq_sum, nilExp_eq_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs :
      (∑ r ∈ Finset.range (2 * m), φ ((r.factorial : ℚ)⁻¹) * (ad x)^[r] D) =
      ∑ r ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (r + 1),
        φ ((i.factorial : ℚ)⁻¹) * x ^ i * D * (φ (((r - i).factorial : ℚ)⁻¹) * (-x) ^ (r - i)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ad_iter_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : ((r.factorial : ℚ)⁻¹) * ((r.choose i : ℕ) : ℚ) =
        ((i.factorial : ℚ)⁻¹) * (((r - i).factorial : ℚ)⁻¹) := by
      have hch : (r.choose i : ℚ) * (i.factorial : ℚ) * ((r - i).factorial : ℚ) =
          (r.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
      have h1 : (r.factorial : ℚ) ≠ 0 := by positivity
      have h2 : (i.factorial : ℚ) ≠ 0 := by positivity
      have h3 : ((r - i).factorial : ℚ) ≠ 0 := by positivity
      have hmul_eq : (r.factorial : ℚ) * ((i.factorial : ℚ)⁻¹ * ((r - i).factorial : ℚ)⁻¹) =
          (r.choose i : ℚ) := by
        rw [← hch]
        calc (r.choose i : ℚ) * (i.factorial : ℚ) * ((r - i).factorial : ℚ) *
              ((i.factorial : ℚ)⁻¹ * ((r - i).factorial : ℚ)⁻¹)
            = (r.choose i : ℚ) * ((i.factorial : ℚ) * (i.factorial : ℚ)⁻¹) *
              (((r - i).factorial : ℚ) * ((r - i).factorial : ℚ)⁻¹) := by ring
          _ = (r.choose i : ℚ) := by rw [mul_inv_cancel₀ h2, mul_inv_cancel₀ h3, mul_one, mul_one]
      rw [← hmul_eq, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
    have hz : ((r.choose i : ℤ) • (x ^ i * D * (-x) ^ (r - i))) =
        φ ((r.choose i : ℕ) : ℚ) * (x ^ i * D * (-x) ^ (r - i)) := by
      rw [natCast_zsmul, nsmul_eq_mul, map_natCast]
    rw [hz, ← mul_assoc, ← map_mul, hcoeff, map_mul]
    calc φ ((i.factorial : ℚ)⁻¹) * φ (((r - i).factorial : ℚ)⁻¹) * (x ^ i * D * (-x) ^ (r - i))
        = φ ((i.factorial : ℚ)⁻¹) * (φ (((r - i).factorial : ℚ)⁻¹) * (x ^ i * D)) * (-x) ^ (r - i) := by
            simp [mul_assoc]
      _ = φ ((i.factorial : ℚ)⁻¹) * ((x ^ i * D) * φ (((r - i).factorial : ℚ)⁻¹)) * (-x) ^ (r - i) := by
            rw [hcomm (((r - i).factorial : ℚ)⁻¹) (x ^ i * D)]
      _ = φ ((i.factorial : ℚ)⁻¹) * x ^ i * D * (φ (((r - i).factorial : ℚ)⁻¹) * (-x) ^ (r - i)) := by
            simp [mul_assoc]
  rw [hrhs]
  have hzero : ∀ i j, ¬ (i < m ∧ j < m) →
      φ ((i.factorial : ℚ)⁻¹) * x ^ i * D * (φ ((j.factorial : ℚ)⁻¹) * (-x) ^ j) = 0 := by
    intro i j hij
    by_cases hi : i < m
    · have hj : m ≤ j := by omega
      have hxj : (-x) ^ j = 0 := by rw [show j = m + (j - m) by omega, pow_add, hnx, zero_mul]
      simp [hxj]
    · have hxi : x ^ i = 0 := by rw [show i = m + (i - m) by omega, pow_add, hx, zero_mul]
      simp [hxi]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => ⟨p.2, p.1 - p.2⟩)
    (fun p hp hne => ?_)
    (fun p₁ hp₁ _ p₂ hp₂ _ heq => ?_)
    (fun q hq hqne => ?_)
    (fun p _ _ => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    by_contra h
    exact hne (hzero p.2 (p.1 - p.2) h)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.snd heq
    cases p₁; cases p₂; dsimp at h1 h2 hp₁ hp₂
    congr 1; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro hz
      rw [Nat.add_sub_cancel_left] at hz
      exact hqne hz
    · cases q; dsimp; congr 1; omega

/-! ### Section 2: Block matrix calculus and weight induction on `TCoalg k V n` -/

private lemma lm_comp_sum {R M N P ι : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (s : Finset ι) (g : ι → M →ₗ[R] N) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

private lemma lm_sum_comp {R M N P ι : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (s : Finset ι) (f : ι → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  ext x
  simp [LinearMap.sum_apply]

private noncomputable def block {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T : Module.End k (TCoalg k V n)) (i j : Fin n) :
    ⨂[k]^(j.1 + 1) V →ₗ[k] ⨂[k]^(i.1 + 1) V :=
  (proj k V n i).comp (T.comp (incl k V n j))

private lemma proj_incl_self {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (i : Fin n) : (proj k V n i).comp (incl k V n i) = LinearMap.id := by
  ext x
  simp [proj, incl]

private lemma proj_incl_ne {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {i j : Fin n} (h : i ≠ j) : (proj k V n i).comp (incl k V n j) = 0 := by
  ext x
  simp [proj, incl, h]

private lemma proj_incl_of_eq {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {i j : Fin n} (h : i = j) :
    (proj k V n i).comp (incl k V n j) =
      (TensorPower.cast k V (by subst h; rfl)).toLinearMap := by
  subst h
  rw [proj_incl_self, TensorPower.cast_refl]
  rfl

private abbrev tone (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] : ⨂[k]^0 V :=
  @GradedMonoid.GOne.one ℕ (fun n => ⨂[k]^n V) _ _

private abbrev tmul {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {a b : ℕ}
    (x : ⨂[k]^a V) (y : ⨂[k]^b V) : ⨂[k]^(a + b) V :=
  @GradedMonoid.GMul.mul ℕ (fun n => ⨂[k]^n V) _ _ a b x y

private lemma tmul_tprod {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {a b : ℕ}
    (f : Fin a → V) (g : Fin b → V) :
    tmul (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k (Fin.append f g) :=
  TensorPower.tprod_mul_tprod k f g

private lemma tensorPower_map_cast_mulEquiv_symm {k V : Type} [CommRing k] [AddCommGroup V]
    [Module k V] {a₁ a₂ b₁ b₂ c : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc₁ : c = a₁ + b₁) (hc₂ : c = a₂ + b₂) :
    (TensorProduct.map (TensorPower.cast k V ha).toLinearMap (TensorPower.cast k V hb).toLinearMap).comp
      (((TensorPower.mulEquiv (R := k) (M := V) (n := a₁) (m := b₁)).symm.toLinearMap).comp
        (TensorPower.cast k V hc₁).toLinearMap) =
    ((TensorPower.mulEquiv (R := k) (M := V) (n := a₂) (m := b₂)).symm.toLinearMap).comp
      (TensorPower.cast k V hc₂).toLinearMap := by
  subst ha; subst hb; subst hc₁
  simp [TensorPower.cast_refl]

private lemma sum_incl_proj {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    ∑ i : Fin n, (incl k V n i).comp (proj k V n i) = LinearMap.id := by
  ext x j
  simp [proj, incl]

private lemma end_ext {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {T₁ T₂ : Module.End k (TCoalg k V n)} (h : ∀ i j, block T₁ i j = block T₂ i j) :
    T₁ = T₂ := by
  have h1 : T₁ = T₁.comp (∑ j : Fin n, (incl k V n j).comp (proj k V n j)) := by
    rw [sum_incl_proj, LinearMap.comp_id]
  have h2 : T₂ = T₂.comp (∑ j : Fin n, (incl k V n j).comp (proj k V n j)) := by
    rw [sum_incl_proj, LinearMap.comp_id]
  apply LinearMap.ext; intro x; funext i
  have hi : ∀ T : Module.End k (TCoalg k V n),
      T x i = ∑ j : Fin n, block T i j (proj k V n j x) := by
    intro T
    have hx : x = ∑ j : Fin n, incl k V n j (proj k V n j x) := by
      have := congrArg (fun f : Module.End k (TCoalg k V n) => f x) (sum_incl_proj (k := k) (V := V) n)
      simpa [LinearMap.sum_apply] using this.symm
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [block, proj]
  rw [hi T₁, hi T₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]

private lemma block_zero {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (i j : Fin n) : block (0 : Module.End k (TCoalg k V n)) i j = 0 := by
  simp [block]

private lemma block_one {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (i j : Fin n) :
    block (1 : Module.End k (TCoalg k V n)) i j =
      if h : i = j then by subst h; exact LinearMap.id else 0 := by
  by_cases h : i = j
  · subst h
    simpa [block, Module.End.one_eq_id] using proj_incl_self (k := k) (V := V) i
  · simpa [block, Module.End.one_eq_id, h] using proj_incl_ne (k := k) (V := V) h

private lemma block_add {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T₁ T₂ : Module.End k (TCoalg k V n)) (i j : Fin n) :
    block (T₁ + T₂) i j = block T₁ i j + block T₂ i j := by
  simp [block, LinearMap.add_comp, LinearMap.comp_add]

private lemma block_sub {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T₁ T₂ : Module.End k (TCoalg k V n)) (i j : Fin n) :
    block (T₁ - T₂) i j = block T₁ i j - block T₂ i j := by
  simp [block, LinearMap.sub_comp, LinearMap.comp_sub]

private lemma block_sum {k V ι : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (s : Finset ι) (f : ι → Module.End k (TCoalg k V n)) (i j : Fin n) :
    block (∑ a ∈ s, f a) i j = ∑ a ∈ s, block (f a) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, block_add, ih, Finset.sum_insert ha]

private lemma block_comp {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T₁ T₂ : Module.End k (TCoalg k V n)) (i j : Fin n) :
    block (T₁ * T₂) i j = ∑ r : Fin n, (block T₁ i r).comp (block T₂ r j) := by
  unfold block
  change (proj k V n i).comp ((T₁.comp T₂).comp (incl k V n j)) = _
  have hmid : T₁.comp T₂ = T₁.comp ((∑ r : Fin n, (incl k V n r).comp (proj k V n r)).comp T₂) := by
    rw [sum_incl_proj, LinearMap.id_comp]
  rw [hmid]
  simp only [lm_sum_comp, lm_comp_sum, LinearMap.comp_assoc]

private lemma block_single {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (a b : Fin n) (g : ⨂[k]^(b.1 + 1) V →ₗ[k] ⨂[k]^(a.1 + 1) V) (i j : Fin n) :
    block ((incl k V n a).comp (g.comp (proj k V n b))) i j =
      if hi : i = a then
        if hj : j = b then by subst hi; subst hj; exact g else 0
      else 0 := by
  unfold block
  by_cases hi : i = a
  · subst hi
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, proj_incl_self, LinearMap.id_comp]
    by_cases hj : j = b
    · subst hj
      rw [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
      simp
    · rw [LinearMap.comp_assoc, proj_incl_ne (Ne.symm hj), LinearMap.comp_zero]
      simp [hj]
  · rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, proj_incl_ne hi, LinearMap.zero_comp,
      LinearMap.zero_comp]
    simp [hi]

private lemma block_incl_left {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (a : Fin n) (h : TCoalg k V n →ₗ[k] ⨂[k]^(a.1 + 1) V) (i j : Fin n) :
    block ((incl k V n a).comp h) i j =
      if hi : i = a then by subst hi; exact h.comp (incl k V n j) else 0 := by
  unfold block
  by_cases hi : i = a
  · subst hi
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, proj_incl_self, LinearMap.id_comp]
    simp
  · rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, proj_incl_ne hi, LinearMap.zero_comp,
      LinearMap.zero_comp]
    simp [hi]

private def IsStrictlyDecreasing {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T : Module.End k (TCoalg k V n)) : Prop :=
  ∀ i j : Fin n, j.1 ≤ i.1 → block T i j = 0

private lemma strictlyDecreasing_pow {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} {T : Module.End k (TCoalg k V n)} (hT : IsStrictlyDecreasing T) :
    ∀ r : ℕ, ∀ i j : Fin n, j.1 < i.1 + r → block (T ^ r) i j = 0 := by
  intro r
  induction r with
  | zero =>
    intro i j hij
    rw [pow_zero, block_one, dif_neg (by intro h; subst h; omega)]
  | succ r ih =>
    intro i j hij
    rw [pow_succ', block_comp]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t.1 ≤ i.1
    · rw [hT i t ht, LinearMap.zero_comp]
    · rw [ih t j (by omega), LinearMap.comp_zero]

private lemma strictlyDecreasing_pow_n {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} {T : Module.End k (TCoalg k V n)} (hT : IsStrictlyDecreasing T) :
    T ^ n = 0 := by
  apply end_ext
  intro i j
  rw [block_zero]
  exact strictlyDecreasing_pow hT n i j (by omega)

private def IsPureWeight {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T : Module.End k (TCoalg k V n)) (w : ℕ) : Prop :=
  ∀ i j : Fin n, j.1 ≠ i.1 + w → block T i j = 0

private lemma pureWeight_comp {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {A B : Module.End k (TCoalg k V n)} {w₁ w₂ : ℕ}
    (hA : IsPureWeight A w₁) (hB : IsPureWeight B w₂) :
    IsPureWeight (A * B) (w₁ + w₂) := by
  intro i j hij
  rw [block_comp]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : r.1 = i.1 + w₁
  · rw [hB r j (by omega), LinearMap.comp_zero]
  · rw [hA i r hr, LinearMap.zero_comp]

private lemma pureWeight_ad {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {A B : Module.End k (TCoalg k V n)} {w₁ w₂ : ℕ}
    (hA : IsPureWeight A w₁) (hB : IsPureWeight B w₂) :
    IsPureWeight (ad A B) (w₁ + w₂) := by
  intro i j hij
  unfold ad
  rw [block_sub, pureWeight_comp hA hB i j hij]
  have h2 : IsPureWeight (B * A) (w₂ + w₁) := pureWeight_comp hB hA
  rw [h2 i j (by omega), sub_zero]

private noncomputable def weightPart {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (T : Module.End k (TCoalg k V n)) (w : ℕ) : Module.End k (TCoalg k V n) :=
  ∑ i : Fin n, ∑ j : Fin n,
    if j.1 = i.1 + w then (incl k V n i).comp ((block T i j).comp (proj k V n j)) else 0

private lemma block_weightPart {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (T : Module.End k (TCoalg k V n)) (w : ℕ) (i j : Fin n) :
    block (weightPart T w) i j = if j.1 = i.1 + w then block T i j else 0 := by
  unfold weightPart
  rw [block_sum]
  simp_rw [block_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases h : j.1 = i.1 + w
      · simp [h, block_single]
      · simp [h, block_zero]
    · intro b _ hb
      by_cases h : b.1 = i.1 + w
      · simp [h, block_single, Ne.symm hb]
      · simp [h, block_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : b.1 = a.1 + w
    · simp [h, block_single, Ne.symm ha]
    · simp [h, block_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma weightPart_isPureWeight {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (T : Module.End k (TCoalg k V n)) (w : ℕ) :
    IsPureWeight (weightPart T w) w := by
  intro i j hij
  rw [block_weightPart, if_neg hij]

private lemma weightPart_add {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (A B : Module.End k (TCoalg k V n)) (w : ℕ) :
    weightPart (A + B) w = weightPart A w + weightPart B w := by
  apply end_ext
  intro i j
  rw [block_add, block_weightPart, block_weightPart, block_weightPart, block_add]
  split_ifs <;> simp

private lemma weightPart_sum {k V ι : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (s : Finset ι) (f : ι → Module.End k (TCoalg k V n)) (w : ℕ) :
    weightPart (∑ a ∈ s, f a) w = ∑ a ∈ s, weightPart (f a) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply end_ext; intro i j
    simp [block_weightPart, block_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, weightPart_add, ih, Finset.sum_insert ha]

private lemma weightPart_of_pureWeight {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} {A : Module.End k (TCoalg k V n)} {w : ℕ} (hA : IsPureWeight A w) :
    weightPart A w = A := by
  apply end_ext
  intro i j
  rw [block_weightPart]
  by_cases h : j.1 = i.1 + w
  · simp [h]
  · simp [h, hA i j h]

private lemma weightPart_eq_zero_of_pureWeight_ne {k V : Type} [CommRing k] [AddCommGroup V]
    [Module k V] {n : ℕ} {A : Module.End k (TCoalg k V n)} {w w' : ℕ}
    (hA : IsPureWeight A w') (hne : w ≠ w') :
    weightPart A w = 0 := by
  apply end_ext
  intro i j
  rw [block_weightPart, block_zero]
  by_cases h : j.1 = i.1 + w
  · simp [h, hA i j (by omega)]
  · simp [h]

private lemma sum_weightPart {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {T : Module.End k (TCoalg k V n)} (hT : IsStrictlyDecreasing T) :
    T = ∑ w ∈ Finset.Ico 1 n, weightPart T w := by
  apply end_ext
  intro i j
  rw [block_sum]
  simp_rw [block_weightPart]
  by_cases hij : j.1 ≤ i.1
  · rw [hT i j hij]
    symm
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw' := Finset.mem_Ico.mp hw
    simp [show j.1 ≠ i.1 + w by omega]
  · rw [Finset.sum_eq_single (j.1 - i.1)]
    · rw [if_pos (by omega)]
    · intro w _ hne
      simp [show j.1 ≠ i.1 + w by omega]
    · intro hmem
      exfalso
      apply hmem
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

private noncomputable def ratToEnd {k M : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup M] [Module k M] : ℚ →+* Module.End k M :=
  (algebraMap k (Module.End k M)).comp (algebraMap ℚ k)

private lemma ratToEnd_comm {k M : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup M] [Module k M] (q : ℚ) (f : Module.End k M) :
    ratToEnd q * f = f * ratToEnd q := by
  ext x
  simp [ratToEnd, Algebra.algebraMap_eq_smul_one]

private lemma block_ratToEnd_mul {k V : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup V] [Module k V] {n : ℕ} (q : ℚ) (T : Module.End k (TCoalg k V n)) (i j : Fin n) :
    block (ratToEnd q * T) i j = (algebraMap ℚ k q) • block T i j := by
  ext x
  simp [block, ratToEnd, Algebra.algebraMap_eq_smul_one, proj]

private lemma weightPart_ratToEnd_mul {k V : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup V] [Module k V] {n : ℕ} (q : ℚ) (T : Module.End k (TCoalg k V n)) (w : ℕ) :
    weightPart (ratToEnd q * T) w = ratToEnd q * weightPart T w := by
  apply end_ext
  intro i j
  rw [block_weightPart, block_ratToEnd_mul, block_ratToEnd_mul, block_weightPart]
  split_ifs <;> simp

private lemma ad_sum_left {E ι : Type} [Ring E] (s : Finset ι) (f : ι → E) (y : E) :
    ad (∑ a ∈ s, f a) y = ∑ a ∈ s, ad (f a) y := by
  unfold ad
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma ad_add_right {E : Type} [Ring E] (x y z : E) :
    ad x (y + z) = ad x y + ad x z := by
  unfold ad; rw [mul_add, add_mul]; abel

private lemma ad_iter_add {E : Type} [Ring E] (x y z : E) (r : ℕ) :
    (ad x)^[r] (y + z) = (ad x)^[r] y + (ad x)^[r] z := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, ad_add_right]

private lemma ad_iter_pureWeight_of_vanish {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (ξ D₂ : Module.End k (TCoalg k V n))
    (hξ : IsStrictlyDecreasing ξ) (hD₂ : IsPureWeight D₂ 1)
    (K : ℕ) (hvan : ∀ w, 1 ≤ w → w < K → ad (weightPart ξ w) D₂ = 0) :
    ∀ r : ℕ, 1 ≤ r → ∀ i j : Fin n, j.1 < i.1 + K + r → block ((ad ξ)^[r] D₂) i j = 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      intro i j hij
      change block (ad ξ D₂) i j = 0
      rw [sum_weightPart hξ, ad_sum_left, block_sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw' := Finset.mem_Ico.mp hw
      by_cases hwK : w < K
      · rw [hvan w hw'.1 hwK, block_zero]
      · exact pureWeight_ad (weightPart_isPureWeight ξ w) hD₂ i j (by omega)
    | succ r' =>
      intro i j hij
      rw [Function.iterate_succ_apply']
      change block (ξ * (ad ξ)^[r' + 1] D₂ - (ad ξ)^[r' + 1] D₂ * ξ) i j = 0
      rw [block_sub, block_comp, block_comp]
      have h1 : ∑ t : Fin n, (block ξ i t).comp (block ((ad ξ)^[r' + 1] D₂) t j) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t.1 ≤ i.1
        · rw [hξ i t ht, LinearMap.zero_comp]
        · rw [ih (by omega) t j (by omega), LinearMap.comp_zero]
      have h2 : ∑ t : Fin n, (block ((ad ξ)^[r' + 1] D₂) i t).comp (block ξ t j) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : j.1 ≤ t.1
        · rw [hξ t j ht, LinearMap.comp_zero]
        · rw [ih (by omega) i t (by omega), LinearMap.zero_comp]
      rw [h1, h2, sub_self]

private lemma ad_iter_strictlyDecreasing_dn {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (ξ Dₙ : Module.End k (TCoalg k V n))
    (hξ : IsStrictlyDecreasing ξ) (hDₙ : IsPureWeight Dₙ (n - 1)) :
    ∀ r : ℕ, 1 ≤ r → (ad ξ)^[r] Dₙ = 0 := by
  have h1 : ad ξ Dₙ = 0 := by
    apply end_ext
    intro i j
    unfold ad
    rw [block_zero, block_sub, block_comp, block_comp]
    have ha : ∑ t : Fin n, (block ξ i t).comp (block Dₙ t j) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t.1 ≤ i.1
      · rw [hξ i t ht, LinearMap.zero_comp]
      · rw [hDₙ t j (by omega), LinearMap.comp_zero]
    have hb : ∑ t : Fin n, (block Dₙ i t).comp (block ξ t j) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : j.1 ≤ t.1
      · rw [hξ t j ht, LinearMap.comp_zero]
      · rw [hDₙ i t (by omega), LinearMap.zero_comp]
    rw [ha, hb, sub_zero]
  intro r hr
  cases r with
  | zero => omega
  | succ r' =>
    induction r' with
    | zero => exact h1
    | succ r'' ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp [ad]

private lemma kaledin_weight_induction {k V : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup V] [Module k V] {n : ℕ} (hn : 3 ≤ n)
    (ξ D₂ Dₙ Dₙ' : Module.End k (TCoalg k V n))
    (hξ : IsStrictlyDecreasing ξ)
    (hD₂ : IsPureWeight D₂ 1)
    (hDₙ : IsPureWeight Dₙ (n - 1)) (hDₙ' : IsPureWeight Dₙ' (n - 1))
    (hconj : D₂ + Dₙ' =
      ∑ r ∈ Finset.range (2 * n), ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] (D₂ + Dₙ)) :
    Dₙ' - Dₙ = ad (weightPart ξ (n - 2)) D₂ := by
  have hsplit : Dₙ' - Dₙ =
      ∑ r ∈ Finset.Ico 1 (2 * n), ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] D₂ := by
    have h0 : ∑ r ∈ Finset.range (2 * n), ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] (D₂ + Dₙ) =
        (D₂ + Dₙ) + ∑ r ∈ Finset.Ico 1 (2 * n),
          ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] (D₂ + Dₙ) := by
      have hico : Finset.range (2 * n) = insert 0 (Finset.Ico 1 (2 * n)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hico, Finset.sum_insert (by simp)]
      simp
    rw [h0] at hconj
    have hkill : ∑ r ∈ Finset.Ico 1 (2 * n),
        ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] (D₂ + Dₙ) =
        ∑ r ∈ Finset.Ico 1 (2 * n), ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] D₂ := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      rw [ad_iter_add, ad_iter_strictlyDecreasing_dn ξ Dₙ hξ hDₙ r hr1, add_zero]
    rw [hkill] at hconj
    have hsub : D₂ + Dₙ' - (D₂ + Dₙ) = Dₙ' - Dₙ := by abel
    rw [← hsub, hconj, add_sub_cancel_left]
  have hvan : ∀ K, K ≤ n - 2 → ∀ w, 1 ≤ w → w < K → ad (weightPart ξ w) D₂ = 0 := by
    intro K
    induction K with
    | zero => intro _ w hw1 hw0; omega
    | succ K ih =>
      intro hK w hw1 hwK
      by_cases hwlt : w < K
      · exact ih (by omega) w hw1 hwlt
      · have hweq : w = K := by omega
        subst hweq
        have hih := ih (by omega)
        have hwp := congrArg (fun T => weightPart T (w + 1)) hsplit
        have hlhs : weightPart (Dₙ' - Dₙ) (w + 1) = 0 := by
          have hp : IsPureWeight (Dₙ' - Dₙ) (n - 1) := by
            intro i j hij; rw [block_sub, hDₙ' i j hij, hDₙ i j hij, sub_self]
          exact weightPart_eq_zero_of_pureWeight_ne hp (by omega)
        rw [hlhs, weightPart_sum] at hwp
        have hico1 : Finset.Ico 1 (2 * n) = insert 1 (Finset.Ico 2 (2 * n)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico1, Finset.sum_insert (by simp)] at hwp
        have hrest : ∑ r ∈ Finset.Ico 2 (2 * n),
            weightPart (ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] D₂) (w + 1) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
          rw [weightPart_ratToEnd_mul]
          have hzero : weightPart ((ad ξ)^[r] D₂) (w + 1) = 0 := by
            apply end_ext; intro i j
            rw [block_weightPart, block_zero]
            split_ifs with h
            · exact ad_iter_pureWeight_of_vanish ξ D₂ hξ hD₂ w hih r (by omega) i j (by omega)
            · rfl
          rw [hzero, mul_zero]
        rw [hrest, add_zero] at hwp
        simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
          Function.iterate_one] at hwp
        have hfirst : weightPart (ad ξ D₂) (w + 1) = ad (weightPart ξ w) D₂ := by
          conv_lhs => rw [sum_weightPart hξ]
          rw [ad_sum_left, weightPart_sum]
          rw [Finset.sum_eq_single w]
          · exact weightPart_of_pureWeight (pureWeight_ad (weightPart_isPureWeight ξ w) hD₂)
          · intro u _ hne
            exact weightPart_eq_zero_of_pureWeight_ne
              (pureWeight_ad (weightPart_isPureWeight ξ u) hD₂) (by omega)
          · intro hmem; exact absurd (Finset.mem_Ico.mpr ⟨hw1, by omega⟩) hmem
        rw [hfirst] at hwp
        exact hwp.symm
  have hvan_all := hvan (n - 2) (le_refl _)
  have hwp := congrArg (fun T => weightPart T (n - 1)) hsplit
  have hlhs : weightPart (Dₙ' - Dₙ) (n - 1) = Dₙ' - Dₙ := by
    refine weightPart_of_pureWeight fun i j hij => ?_
    rw [block_sub, hDₙ' i j hij, hDₙ i j hij, sub_self]
  rw [hlhs, weightPart_sum] at hwp
  have hico1 : Finset.Ico 1 (2 * n) = insert 1 (Finset.Ico 2 (2 * n)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico1, Finset.sum_insert (by simp)] at hwp
  have hrest : ∑ r ∈ Finset.Ico 2 (2 * n),
      weightPart (ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] D₂) (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
    rw [weightPart_ratToEnd_mul]
    have hzero : weightPart ((ad ξ)^[r] D₂) (n - 1) = 0 := by
      apply end_ext; intro i j
      rw [block_weightPart, block_zero]
      split_ifs with h
      · exact ad_iter_pureWeight_of_vanish ξ D₂ hξ hD₂ (n - 2) hvan_all r (by omega) i j (by omega)
      · rfl
    rw [hzero, mul_zero]
  rw [hrest, add_zero] at hwp
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
    Function.iterate_one] at hwp
  have hfirst : weightPart (ad ξ D₂) (n - 1) = ad (weightPart ξ (n - 2)) D₂ := by
    conv_lhs => rw [sum_weightPart hξ]
    rw [ad_sum_left, weightPart_sum]
    rw [Finset.sum_eq_single (n - 2)]
    · have hadd : n - 2 + 1 = n - 1 := by omega
      rw [← hadd]
      exact weightPart_of_pureWeight (pureWeight_ad (weightPart_isPureWeight ξ (n - 2)) hD₂)
    · intro u _ hne
      exact weightPart_eq_zero_of_pureWeight_ne
        (pureWeight_ad (weightPart_isPureWeight ξ u) hD₂) (by omega)
    · intro hmem; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem
  rw [hfirst] at hwp
  exact hwp

/-! ### Section 3: Bar coderivations, logarithm of `F`, and equivalence for `n ≥ 3` -/

private lemma barDiff2Step_zero {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) :
    barDiff2Step k V σ b₂ 0 = b₂ := by
  unfold barDiff2Step
  rw [Fin.sum_univ_one]
  apply PiTensorProduct.ext
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Fin.val_zero, Nat.sub_zero]
  have h1 : (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 0)).symm
      (TensorPower.cast k V (show 0 + 2 = (0 + 2) + (0 - 0) by omega) (PiTensorProduct.tprod k f)) =
      PiTensorProduct.tprod k f ⊗ₜ[k] tone k V := by
    apply (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 0)).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    change tmul (PiTensorProduct.tprod k f) (tone k V) = _
    have hmul := TensorPower.mul_one (R := k) (M := V) (PiTensorProduct.tprod k f)
    simpa [tone, tmul, TensorPower.cast_refl] using hmul
  rw [h1, TensorProduct.map_tmul]
  have h2 : (TensorPower.mulEquiv (R := k) (M := V) (n := 0) (m := 2)).symm
      (PiTensorProduct.tprod k f) =
      tone k V ⊗ₜ[k] PiTensorProduct.tprod k f := by
    apply (TensorPower.mulEquiv (R := k) (M := V) (n := 0) (m := 2)).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    change tmul (tone k V) (PiTensorProduct.tprod k f) = _
    have hmul := TensorPower.one_mul (R := k) (M := V) (PiTensorProduct.tprod k f)
    simpa [tone, tmul, TensorPower.cast_refl] using hmul
  simp only [LinearEquiv.coe_coe, h2, LinearMap.id_apply, TensorProduct.map_tmul]
  have hσ0 : tensorPowMap k V σ 0 (tone k V) = tone k V := by
    unfold tensorPowMap
    dsimp only [tone]
    rw [TensorPower.gOne_def, PiTensorProduct.map_tprod]
    congr 1; ext i; exact Fin.elim0 i
  rw [hσ0]
  change TensorPower.cast k V (show (0 + 1) + 0 = 1 by omega)
    (tmul (tmul (tone k V) (b₂ (PiTensorProduct.tprod k f))) (tone k V)) = _
  rw [TensorPower.mul_one]
  have h := TensorPower.one_mul (R := k) (M := V) (b₂ (PiTensorProduct.tprod k f))
  simpa [tone, tmul, TensorPower.cast_refl] using h

private lemma block_barDiff2 {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (i j : Fin n) :
    block (barDiff2 k V n σ b₂) i j =
      if h : j.1 = i.1 + 1 then
        (barDiff2Step k V σ b₂ i.1).comp
          ((TensorPower.cast k V (show j.1 + 1 = i.1 + 2 by omega)).toLinearMap)
      else 0 := by
  unfold barDiff2
  rw [block_sum]
  by_cases h : j.1 = i.1 + 1
  · have hi : i.1 < n - 1 := by omega
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · rw [block_incl_left, dif_pos rfl, dif_pos h]
      simp only [LinearMap.comp_assoc]
      rw [proj_incl_of_eq (Fin.ext (by change i.1 + 1 = j.1; omega))]
      apply LinearMap.ext; intro x; simp
    · intro m _ hne
      rw [block_incl_left]
      have hne' : i ≠ ⟨m.1, by omega⟩ := by
        intro heq; apply hne; exact Fin.ext (congrArg Fin.val heq).symm
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [block_incl_left]
    split_ifs with h1
    · subst h1
      have hne : (⟨m.1 + 1, by omega⟩ : Fin n) ≠ j := by
        intro heq; apply h; exact (congrArg Fin.val heq).symm
      simp only [LinearMap.comp_assoc, proj_incl_ne hne, LinearMap.comp_zero]
    · rfl

private lemma barDiff2_isPureWeight {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) :
    IsPureWeight (barDiff2 k V n σ b₂) 1 := by
  intro i j hij
  rw [block_barDiff2, dif_neg hij]

private lemma barDiffN_isPureWeight {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (bₙ : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
    IsPureWeight (barDiffN k V n hn bₙ) (n - 1) := by
  intro i j hij
  unfold barDiffN
  rw [block_incl_left]
  split_ifs with h1
  · subst h1
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
      intro heq; apply hij; have := congrArg Fin.val heq; dsimp at this ⊢; omega
    simp only [LinearMap.comp_assoc, proj_incl_ne hne, LinearMap.comp_zero]
  · rfl

private lemma block_barDiffN_top {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (bₙ : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
    block (barDiffN k V n hn bₙ) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      bₙ.comp (TensorPower.cast k V (show n - 1 + 1 = n by omega)).toLinearMap := by
  unfold barDiffN
  rw [block_incl_left, dif_pos rfl]
  simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]

private lemma isBarCoalgAuto_nilLog_coderiv {k V : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup V] [Module k V] {n : ℕ} (hn : 1 ≤ n)
    {F : Module.End k (TCoalg k V n)} (hF : IsBarCoalgAuto k V n F) :
    let N : Module.End k (TCoalg k V n) := F - 1
    let ξ : Module.End k (TCoalg k V n) := nilLog ratToEnd n N
    IsStrictlyDecreasing N ∧ IsStrictlyDecreasing ξ ∧
      nilExp ratToEnd n ξ = F ∧
      (deconcat k V n).comp ξ =
        (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp (deconcat k V n) := by
  set N : Module.End k (TCoalg k V n) := F - 1
  set ξ : Module.End k (TCoalg k V n) := nilLog ratToEnd n N
  have hNdec : IsStrictlyDecreasing N := by
    intro i j hij
    rw [block_sub, block_one]
    by_cases h : i = j
    · subst h; simp [block, hF.2.2 i]
    · simp [block, h, hF.2.1 i j (by omega)]
  have hNpow : N ^ n = 0 := strictlyDecreasing_pow_n hNdec
  have hξdec : IsStrictlyDecreasing ξ := by
    intro i j hij
    rw [show ξ = nilLog ratToEnd n N from rfl, nilLog_eq_sum, block_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [block_ratToEnd_mul, strictlyDecreasing_pow hNdec (r + 1) i j (by omega), smul_zero]
  have hexp : nilExp ratToEnd n ξ = F := by
    rw [show ξ = nilLog ratToEnd n N from rfl, nilExp_nilLog ratToEnd ratToEnd_comm hn hNpow]
    simp [N]
  have hNL_pow : (TensorProduct.map N (1 : Module.End k (TCoalg k V n))) ^ n = 0 := by
    have hp : ∀ r, (TensorProduct.map N (1 : Module.End k (TCoalg k V n))) ^ r =
        TensorProduct.map (N ^ r) (1 : Module.End k (TCoalg k V n)) := by
      intro r; induction r with
      | zero => simp [Module.End.one_eq_id]
      | succ r ih =>
        rw [pow_succ, pow_succ, ih]
        change (TensorProduct.map (N ^ r) 1).comp (TensorProduct.map N 1) = _
        rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id]
        rfl
    rw [hp n, hNpow]
    apply TensorProduct.ext'; intro x y; simp
  have hNR_pow : (TensorProduct.map (1 : Module.End k (TCoalg k V n)) N) ^ n = 0 := by
    have hp : ∀ r, (TensorProduct.map (1 : Module.End k (TCoalg k V n)) N) ^ r =
        TensorProduct.map (1 : Module.End k (TCoalg k V n)) (N ^ r) := by
      intro r; induction r with
      | zero => simp [Module.End.one_eq_id]
      | succ r ih =>
        rw [pow_succ, pow_succ, ih]
        change (TensorProduct.map 1 (N ^ r)).comp (TensorProduct.map 1 N) = _
        rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id]
        rfl
    rw [hp n, hNpow]
    apply TensorProduct.ext'; intro x y; simp
  have hcommLR : Commute
      (TensorProduct.map N (1 : Module.End k (TCoalg k V n)))
      (TensorProduct.map (1 : Module.End k (TCoalg k V n)) N) := by
    change (TensorProduct.map N 1).comp (TensorProduct.map 1 N) =
      (TensorProduct.map 1 N).comp (TensorProduct.map N 1)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    simp [Module.End.one_eq_id]
  have hFF : TensorProduct.map F F =
      (1 + TensorProduct.map N (1 : Module.End k (TCoalg k V n))) *
      (1 + TensorProduct.map (1 : Module.End k (TCoalg k V n)) N) := by
    have hF1 : F = 1 + N := by simp [N]
    rw [hF1]
    change TensorProduct.map (1 + N) (1 + N) =
      (1 + TensorProduct.map N 1).comp (1 + TensorProduct.map 1 N)
    apply TensorProduct.ext'; intro x y
    simp [Module.End.one_eq_id, TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  have hlogL : nilLog ratToEnd n (TensorProduct.map N (1 : Module.End k (TCoalg k V n))) =
      TensorProduct.map ξ LinearMap.id := by
    rw [nilLog_eq_sum, show ξ = nilLog ratToEnd n N from rfl, nilLog_eq_sum]
    apply TensorProduct.ext'; intro x y
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hp : (TensorProduct.map N (1 : Module.End k (TCoalg k V n))) ^ (r + 1) =
        TensorProduct.map (N ^ (r + 1)) (1 : Module.End k (TCoalg k V n)) := by
      clear hFF hNL_pow hNR_pow hcommLR
      induction (r + 1) with
      | zero => simp [Module.End.one_eq_id]
      | succ s ih =>
        rw [pow_succ, pow_succ, ih]
        change (TensorProduct.map (N ^ s) 1).comp (TensorProduct.map N 1) = _
        rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id]; rfl
    rw [hp]
    simp [ratToEnd, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, TensorProduct.smul_tmul']
  have hlogR : nilLog ratToEnd n (TensorProduct.map (1 : Module.End k (TCoalg k V n)) N) =
      TensorProduct.map LinearMap.id ξ := by
    rw [nilLog_eq_sum, show ξ = nilLog ratToEnd n N from rfl, nilLog_eq_sum]
    apply TensorProduct.ext'; intro x y
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hp : (TensorProduct.map (1 : Module.End k (TCoalg k V n)) N) ^ (r + 1) =
        TensorProduct.map (1 : Module.End k (TCoalg k V n)) (N ^ (r + 1)) := by
      clear hFF hNL_pow hNR_pow hcommLR
      induction (r + 1) with
      | zero => simp [Module.End.one_eq_id]
      | succ s ih =>
        rw [pow_succ, pow_succ, ih]
        change (TensorProduct.map 1 (N ^ s)).comp (TensorProduct.map 1 N) = _
        rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id]; rfl
    rw [hp]
    simp [ratToEnd, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, TensorProduct.tmul_smul]
  have hdeconcat_pow : ∀ r : ℕ,
      (deconcat k V n).comp (N ^ r) = ((TensorProduct.map F F - 1) ^ r).comp (deconcat k V n) := by
    intro r
    induction r with
    | zero => simp [Module.End.one_eq_id]
    | succ r ih =>
      rw [pow_succ', pow_succ']
      change (deconcat k V n).comp (N.comp (N ^ r)) =
        ((TensorProduct.map F F - 1).comp ((TensorProduct.map F F - 1) ^ r)).comp (deconcat k V n)
      have hstep : (deconcat k V n).comp N = (TensorProduct.map F F - 1).comp (deconcat k V n) := by
        simp only [N, LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id,
          LinearMap.comp_id, LinearMap.id_comp, hF.1]
      rw [← LinearMap.comp_assoc, hstep, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
  have hcoderiv : (deconcat k V n).comp ξ =
      (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp (deconcat k V n) := by
    have h1 : (deconcat k V n).comp (nilLog ratToEnd (2 * n) N) =
        (nilLog ratToEnd (2 * n) (TensorProduct.map F F - 1)).comp (deconcat k V n) := by
      rw [nilLog_eq_sum, nilLog_eq_sum, lm_comp_sum, lm_sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (deconcat k V n).comp ((ratToEnd _).comp (N ^ (r + 1))) =
        ((ratToEnd _).comp ((TensorProduct.map F F - 1) ^ (r + 1))).comp (deconcat k V n)
      apply LinearMap.ext; intro x
      have hrat : ∀ {M : Type} [AddCommGroup M] [Module k M] (q : ℚ) (y : M),
          ratToEnd q y = (algebraMap ℚ k q) • y := fun {M} _ _ q y => by
        change (algebraMap k (Module.End k M) (algebraMap ℚ k q)) y = _
        rw [Algebra.algebraMap_eq_smul_one]
        rfl
      simp only [LinearMap.comp_apply, hrat, map_smul]
      exact congrArg (fun z => (algebraMap ℚ k _) • z) (congrArg (fun f => f x) (hdeconcat_pow (r + 1)))
    rw [nilLog_congr_deg ratToEnd (by omega : n ≤ 2 * n) hNpow] at h1
    rw [hFF, nilLog_mul ratToEnd ratToEnd_comm hn hcommLR hNL_pow hNR_pow, hlogL, hlogR] at h1
    exact h1
  exact ⟨hNdec, hξdec, hexp, hcoderiv⟩

private lemma coderiv_block_1_top {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (ξ : Module.End k (TCoalg k V n))
    (hcoderiv : (deconcat k V n).comp ξ =
      (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp (deconcat k V n)) :
    let φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V :=
      (block ξ ⟨0, by omega⟩ ⟨n - 2, by omega⟩).comp
        (TensorPower.cast k V (show n - 1 = n - 2 + 1 by omega)).toLinearMap
    block ξ ⟨1, by omega⟩ ⟨n - 1, by omega⟩ =
      ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
        (((TensorProduct.map φ LinearMap.id).comp
            (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap))) +
         ((TensorProduct.map LinearMap.id φ).comp
            (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap)))) := by
  intro φ
  set P00 : TCoalg k V n ⊗[k] TCoalg k V n →ₗ[k] ⨂[k]^1 V ⊗[k] ⨂[k]^1 V :=
    TensorProduct.map (proj k V n ⟨0, by omega⟩) (proj k V n ⟨0, by omega⟩)
  have heq := congrArg (fun f => P00.comp (f.comp (incl k V n ⟨n - 1, by omega⟩))) hcoderiv
  have hlhs : P00.comp (((deconcat k V n).comp ξ).comp (incl k V n ⟨n - 1, by omega⟩)) =
      ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.toLinearMap).comp
        (block ξ ⟨1, by omega⟩ ⟨n - 1, by omega⟩) := by
    unfold deconcat P00
    simp only [lm_sum_comp, lm_comp_sum, LinearMap.comp_assoc]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · rw [Fin.sum_univ_one]
      rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp,
        proj_incl_of_eq (Fin.ext rfl : (⟨0, by omega⟩ : Fin n) = ⟨(0 : Fin 1).1, by omega⟩),
        proj_incl_of_eq (Fin.ext rfl : (⟨0, by omega⟩ : Fin n) = ⟨(⟨1, by omega⟩ : Fin n).1 - 1 - (0 : Fin 1).1, by omega⟩)]
      simp only [TensorPower.cast_refl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
        LinearMap.id_comp]
      rfl
    · intro m _ hm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp]
      by_cases hi0 : i.1 = 0
      · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨m.1 - 1 - i.1, by omega⟩ := by
          intro heq; apply hm; apply Fin.ext
          have := congrArg Fin.val heq; dsimp at this; change m.1 = 1; omega
        rw [proj_incl_ne hne]
        ext x; simp
      · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1, Nat.lt_trans i.2 m.2⟩ := by
          intro heq; apply hi0; exact (congrArg Fin.val heq).symm
        rw [proj_incl_ne hne]
        ext x; simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hrhs :
      P00.comp (((TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp
        (deconcat k V n)).comp (incl k V n ⟨n - 1, by omega⟩)) =
      (TensorProduct.map φ LinearMap.id).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap)) +
      (TensorProduct.map LinearMap.id φ).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap)) := by
    have hde : (deconcat k V n).comp (incl k V n ⟨n - 1, by omega⟩) =
        ∑ i : Fin (n - 1),
          (TensorProduct.map
              (incl k V n ⟨i.1, by omega⟩)
              (incl k V n ⟨n - 1 - 1 - i.1, by omega⟩)).comp
            (((TensorPower.mulEquiv (R := k) (M := V)
                (n := i.1 + 1) (m := n - 1 - 1 - i.1 + 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = (i.1 + 1) + (n - 1 - 1 - i.1 + 1) by omega)).toLinearMap)) := by
      unfold deconcat
      rw [lm_sum_comp]
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · rw [lm_sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
      · intro m _ hm
        rw [lm_sum_comp]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [LinearMap.comp_assoc, proj_incl_ne hm, LinearMap.comp_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [LinearMap.comp_assoc, hde, LinearMap.add_comp, LinearMap.comp_add,
      lm_comp_sum, lm_comp_sum, lm_comp_sum, lm_comp_sum]
    dsimp only [P00]
    congr 1
    · rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
      · rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp,
          ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
        rw [proj_incl_of_eq (Fin.ext (by dsimp; omega))]
        have hcomp : ((proj k V n ⟨0, by omega⟩).comp ξ).comp (incl k V n ⟨n - 2, by omega⟩) =
            block ξ ⟨0, by omega⟩ ⟨n - 2, by omega⟩ := by
          rw [LinearMap.comp_assoc]; rfl
        rw [hcomp]
        have hmc := tensorPower_map_cast_mulEquiv_symm (k := k) (V := V)
          (show n - 1 = n - 2 + 1 by omega) (show 1 = n - 1 - 1 - (n - 2) + 1 by omega)
          (show n - 1 + 1 = (n - 1) + 1 by omega)
          (show n - 1 + 1 = (n - 2 + 1) + (n - 1 - 1 - (n - 2) + 1) by omega)
        rw [← hmc, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
        have hid : (TensorPower.cast k V (show n - 1 - 1 - (n - 2) + 1 = 0 + 1 by omega)).toLinearMap.comp
            (TensorPower.cast k V (show 1 = n - 1 - 1 - (n - 2) + 1 by omega)).toLinearMap =
            LinearMap.id := by
          apply LinearMap.ext; intro x; simp
        rw [hid]
      · intro i _ hi
        rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp,
          ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1 - 1 - i.1, by omega⟩ := by
          intro heq; apply hi; apply Fin.ext
          have := congrArg Fin.val heq; dsimp at this; change i.1 = n - 2; omega
        rw [proj_incl_ne hne]
        ext x; simp
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp,
          ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id, proj_incl_self]
        have hcomp : ((proj k V n ⟨0, by omega⟩).comp ξ).comp (incl k V n ⟨n - 1 - 1 - 0, by omega⟩) =
            block ξ ⟨0, by omega⟩ ⟨n - 2, by omega⟩ := by
          rw [LinearMap.comp_assoc]; rfl
        rw [hcomp]
        have hmc := tensorPower_map_cast_mulEquiv_symm (k := k) (V := V)
          (show 1 = 0 + 1 by omega) (show n - 1 = n - 1 - 1 - 0 + 1 by omega)
          (show n - 1 + 1 = 1 + (n - 1) by omega)
          (show n - 1 + 1 = (0 + 1) + (n - 1 - 1 - 0 + 1) by omega)
        rw [← hmc, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
        have hid : (LinearMap.id (R := k) (M := ⨂[k]^1 V)).comp
            (TensorPower.cast k V (show 1 = 0 + 1 by omega)).toLinearMap = LinearMap.id := by
          rw [TensorPower.cast_refl]; rfl
        rw [hid]
      · intro i _ hi
        rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp,
          ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩ := by
          intro heq; apply hi; apply Fin.ext
          have := congrArg Fin.val heq; dsimp at this; change i.1 = 0; omega
        rw [proj_incl_ne hne]
        ext x; simp
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hlhs, hrhs] at heq
  have hfinal := congrArg
    (fun f => (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap.comp f) heq
  simpa only [← LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, LinearMap.id_comp] using hfinal

private lemma block_ad_pureWeight_hochDiff {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (ξ' : Module.End k (TCoalg k V n))
    (hξ' : IsPureWeight ξ' (n - 2))
    (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V)
    (h0 : block ξ' ⟨0, by omega⟩ ⟨n - 2, by omega⟩ =
      φ.comp (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap)
    (h1 : block ξ' ⟨1, by omega⟩ ⟨n - 1, by omega⟩ =
      ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
        (((TensorProduct.map φ LinearMap.id).comp
            (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap))) +
         ((TensorProduct.map LinearMap.id φ).comp
            (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap))))) :
    block (ad ξ' (barDiff2 k V n σ b₂)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      (hochDiff k V n hn σ b₂ φ).comp
        (TensorPower.cast k V (show n - 1 + 1 = n by omega)).toLinearMap := by
  unfold ad
  rw [block_sub, block_comp, block_comp]
  have ha : ∑ r : Fin n,
      (block ξ' ⟨0, by omega⟩ r).comp (block (barDiff2 k V n σ b₂) r ⟨n - 1, by omega⟩) =
      (block ξ' ⟨0, by omega⟩ ⟨n - 2, by omega⟩).comp
        (block (barDiff2 k V n σ b₂) ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
    · intro r _ hr
      rw [hξ' ⟨0, by omega⟩ r (by intro heq; apply hr; apply Fin.ext; change r.1 = n - 2; dsimp at heq; omega),
        LinearMap.zero_comp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hb : ∑ r : Fin n,
      (block (barDiff2 k V n σ b₂) ⟨0, by omega⟩ r).comp (block ξ' r ⟨n - 1, by omega⟩) =
      (block (barDiff2 k V n σ b₂) ⟨0, by omega⟩ ⟨1, by omega⟩).comp
        (block ξ' ⟨1, by omega⟩ ⟨n - 1, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · intro r _ hr
      rw [barDiff2_isPureWeight σ b₂ ⟨0, by omega⟩ r
        (by intro heq; apply hr; apply Fin.ext; dsimp at heq; omega), LinearMap.zero_comp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [ha, hb, h0, h1, block_barDiff2, block_barDiff2]
  rw [dif_pos (show n - 1 = n - 2 + 1 by omega), dif_pos (show (1 : ℕ) = 0 + 1 by omega),
    barDiff2Step_zero]
  have hcast0 : TensorPower.cast k V (show 1 + 1 = 0 + 2 by omega) = LinearEquiv.refl k _ :=
    TensorPower.cast_refl k V rfl
  rw [hcast0, LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  unfold hochDiff
  rw [LinearMap.sub_comp]
  congr 1
  · simp only [LinearMap.comp_assoc]
    congr 2
    apply LinearMap.ext; intro x
    simp
  · simp only [LinearMap.comp_assoc, LinearMap.add_comp, LinearMap.comp_add]
    congr 2
    · congr 2
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorPower.cast_cast]
    · congr 2
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorPower.cast_cast]

private lemma specCoderiv_isPureWeight {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    IsPureWeight (specCoderiv k V n hn φ) (n - 2) := by
  intro i j hij
  unfold specCoderiv
  rw [block_add, block_incl_left, block_incl_left]
  by_cases hi0 : i = ⟨0, by omega⟩
  · have hi1 : i ≠ ⟨1, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val hi0; have h2 := congrArg Fin.val h; dsimp at h1 h2; omega
    rw [dif_pos hi0, dif_neg hi1, add_zero]
    subst hi0
    have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ j := by
      intro heq; apply hij; have := congrArg Fin.val heq; dsimp at this ⊢; omega
    simp only [LinearMap.comp_assoc, proj_incl_ne hne, LinearMap.comp_zero]
  · rw [dif_neg hi0, zero_add]
    by_cases hi1 : i = ⟨1, by omega⟩
    · rw [dif_pos hi1]
      subst hi1
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
        intro heq; apply hij; have := congrArg Fin.val heq; dsimp at this ⊢; omega
      simp only [LinearMap.comp_assoc, proj_incl_ne hne, LinearMap.comp_zero]
    · rw [dif_neg hi1]

private lemma specCoderiv_blocks {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    block (specCoderiv k V n hn φ) ⟨0, by omega⟩ ⟨n - 2, by omega⟩ =
      φ.comp (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap ∧
    block (specCoderiv k V n hn φ) ⟨1, by omega⟩ ⟨n - 1, by omega⟩ =
      ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
        (((TensorProduct.map φ LinearMap.id).comp
            (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap))) +
         ((TensorProduct.map LinearMap.id φ).comp
            (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap)))) := by
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  constructor
  · unfold specCoderiv
    rw [block_add, block_incl_left, block_incl_left, dif_pos rfl, dif_neg hne01, add_zero]
    simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
  · unfold specCoderiv
    rw [block_add, block_incl_left, block_incl_left, dif_neg (Ne.symm hne01), dif_pos rfl, zero_add]
    simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]

private lemma incl_comp_cast {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} {a b : Fin n} (h : a = b) (hc : a.1 + 1 = b.1 + 1) :
    (incl k V n b).comp (TensorPower.cast k V hc).toLinearMap = incl k V n a := by
  subst h; simp [TensorPower.cast_refl]

private lemma specCoderiv_isCoderiv {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    (deconcat k V n).comp (specCoderiv k V n hn φ) =
      (TensorProduct.map (specCoderiv k V n hn φ) LinearMap.id +
        TensorProduct.map LinearMap.id (specCoderiv k V n hn φ)).comp (deconcat k V n) := by
  set ξ : Module.End k (TCoalg k V n) := specCoderiv k V n hn φ
  have hξw : IsPureWeight ξ (n - 2) := specCoderiv_isPureWeight hn φ

  have hdecomp : ∀ m : Fin n,
      ((deconcat k V n).comp ξ).comp (incl k V n m) =
      ((TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp
        (deconcat k V n)).comp (incl k V n m) := by
    intro m
    have hde_m : (deconcat k V n).comp (incl k V n m) =
        ∑ i : Fin m.1,
          (TensorProduct.map
              (incl k V n ⟨i.1, Nat.lt_trans i.2 m.2⟩)
              (incl k V n ⟨m.1 - 1 - i.1, by omega⟩)).comp
            (((TensorPower.mulEquiv (R := k) (M := V)
                (n := i.1 + 1) (m := m.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
              ((TensorPower.cast k V (show m.1 + 1 = (i.1 + 1) + (m.1 - 1 - i.1 + 1) by omega)).toLinearMap)) := by
      unfold deconcat
      rw [lm_sum_comp, Finset.sum_eq_single m]
      · rw [lm_sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
      · intro m' _ hm'
        rw [lm_sum_comp]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [LinearMap.comp_assoc, proj_incl_ne hm', LinearMap.comp_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hξ_incl : ∀ a : Fin n, ξ.comp (incl k V n a) =
        ∑ b : Fin n, (incl k V n b).comp (block ξ b a) := by
      intro a
      have hid := sum_incl_proj (k := k) (V := V) n
      calc ξ.comp (incl k V n a)
          = (LinearMap.id.comp ξ).comp (incl k V n a) := by rw [LinearMap.id_comp]
        _ = ((∑ b : Fin n, (incl k V n b).comp (proj k V n b)).comp ξ).comp (incl k V n a) := by
            rw [hid]
        _ = ∑ b : Fin n, (incl k V n b).comp (block ξ b a) := by
            simp only [lm_sum_comp, LinearMap.comp_assoc]; rfl
    by_cases hm : m.1 = n - 1
    · have hmeq : m = ⟨n - 1, by omega⟩ := Fin.ext hm
      rw [hmeq] at hde_m ⊢
      rw [LinearMap.comp_assoc, hξ_incl, lm_comp_sum,
        Finset.sum_eq_single ⟨1, by omega⟩]
      · rw [← LinearMap.comp_assoc]
        have hde1 : (deconcat k V n).comp (incl k V n ⟨1, by omega⟩) =
            (TensorProduct.map (incl k V n ⟨0, by omega⟩) (incl k V n ⟨0, by omega⟩)).comp
              ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.toLinearMap) := by
          unfold deconcat
          rw [lm_sum_comp, Finset.sum_eq_single ⟨1, by omega⟩]
          · rw [lm_sum_comp, Fin.sum_univ_one]
            simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id, Fin.val_zero,
              Nat.sub_zero]
            have hc : TensorPower.cast k V (show 1 + 1 = (0 + 1) + (1 - 1 - 0 + 1) by omega) =
                LinearEquiv.refl k _ := TensorPower.cast_refl k V rfl
            rw [hc, LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
          · intro m' _ hm'
            rw [lm_sum_comp]
            refine Finset.sum_eq_zero fun i _ => ?_
            simp only [LinearMap.comp_assoc, proj_incl_ne hm', LinearMap.comp_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hde1, LinearMap.comp_assoc, (specCoderiv_blocks hn φ).2]
        have hinv : ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.toLinearMap).comp
            ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap) = LinearMap.id := by
          apply LinearMap.ext; intro x; simp
        rw [← LinearMap.comp_assoc _ _ ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.toLinearMap),
          hinv, LinearMap.id_comp]
        rw [LinearMap.comp_assoc _ _ (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ),
          hde_m, LinearMap.add_comp, lm_comp_sum, lm_comp_sum, LinearMap.comp_add]
        congr 1
        · rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
          · rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
            conv_rhs => rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
            rw [hξ_incl, Finset.sum_eq_single ⟨0, by omega⟩]
            · rw [(specCoderiv_blocks hn φ).1]
              have hmc := tensorPower_map_cast_mulEquiv_symm (k := k) (V := V)
                (show n - 1 = n - 2 + 1 by omega) (show 1 = n - 1 - 1 - (n - 2) + 1 by omega)
                (show n - 1 + 1 = (n - 1) + 1 by omega)
                (show n - 1 + 1 = (n - 2 + 1) + (n - 1 - 1 - (n - 2) + 1) by omega)
              conv_rhs => rw [← hmc, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
              have hright :
                  (incl k V n ⟨(⟨n - 1, by omega⟩ : Fin n).1 - 1 - (⟨n - 2, by omega⟩ : Fin (n - 1)).1, by omega⟩).comp
                    (TensorPower.cast k V (show 1 = n - 1 - 1 - (n - 2) + 1 by omega)).toLinearMap =
                  incl k V n ⟨0, by omega⟩ :=
                incl_comp_cast
                  (a := ⟨0, by omega⟩)
                  (b := ⟨(⟨n - 1, by omega⟩ : Fin n).1 - 1 - (⟨n - 2, by omega⟩ : Fin (n - 1)).1, by omega⟩)
                  (Fin.ext (by dsimp; omega)) _
              have hcast2 :
                  (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap.comp
                    (TensorPower.cast k V (show n - 1 = n - 2 + 1 by omega)).toLinearMap =
                  LinearMap.id := by
                ext x; simp
              rw [hright, LinearMap.comp_assoc, LinearMap.comp_assoc, hcast2, LinearMap.comp_id]
            · intro b _ hb
              rw [hξw b ⟨n - 2, by omega⟩ (by intro h; apply hb; apply Fin.ext; change b.1 = 0; dsimp at h; omega),
                LinearMap.comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hi
            rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hξ_incl]
            have hzero : ∑ b : Fin n, (incl k V n b).comp (block ξ b ⟨i.1, Nat.lt_trans i.2 (by omega)⟩) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [hξw b ⟨i.1, _⟩ (by intro h; apply hi; apply Fin.ext; change i.1 = n - 2; dsimp at h; omega),
                LinearMap.comp_zero]
            rw [hzero]; ext x; simp
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
            conv_rhs => rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
            rw [hξ_incl, Finset.sum_eq_single ⟨0, by omega⟩]
            · have hblk : block ξ ⟨0, by omega⟩ ⟨(⟨n - 1, by omega⟩ : Fin n).1 - 1 - (⟨0, by omega⟩ : Fin (n - 1)).1, by omega⟩ =
                  block ξ ⟨0, by omega⟩ ⟨n - 2, by omega⟩ := rfl
              rw [hblk, (specCoderiv_blocks hn φ).1]
              have hmc := tensorPower_map_cast_mulEquiv_symm (k := k) (V := V)
                (show 1 = 0 + 1 by omega) (show n - 1 = n - 1 - 1 - 0 + 1 by omega)
                (show n - 1 + 1 = 1 + (n - 1) by omega)
                (show n - 1 + 1 = (0 + 1) + (n - 1 - 1 - 0 + 1) by omega)
              conv_rhs => rw [← hmc, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
              have hcast1 : TensorPower.cast k V (show 1 = 0 + 1 by omega) =
                  LinearEquiv.refl k _ := TensorPower.cast_refl k V rfl
              have hcast2 :
                  (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap.comp
                    (TensorPower.cast k V (show n - 1 = n - 1 - 1 - 0 + 1 by omega)).toLinearMap =
                  LinearMap.id := by
                ext x; simp
              rw [hcast1, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
                LinearMap.comp_assoc, LinearMap.comp_assoc, hcast2, LinearMap.comp_id]
            · intro b _ hb
              have hb0 : block ξ b ⟨(⟨n - 1, by omega⟩ : Fin n).1 - 1 - (⟨0, by omega⟩ : Fin (n - 1)).1, by omega⟩ = 0 :=
                hξw b _ (by intro h; apply hb; apply Fin.ext; change b.1 = 0; dsimp at h; omega)
              rw [hb0, LinearMap.comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hi
            rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hξ_incl]
            have hzero : ∑ b : Fin n, (incl k V n b).comp (block ξ b ⟨n - 1 - 1 - i.1, by omega⟩) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [hξw b ⟨n - 1 - 1 - i.1, by omega⟩ (by intro h; apply hi; apply Fin.ext; change i.1 = 0; dsimp at h; omega),
                LinearMap.comp_zero]
            rw [hzero]; ext x; simp
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro b _ hb
        rw [hξw b ⟨n - 1, by omega⟩ (by intro h; apply hb; apply Fin.ext; change b.1 = 1; dsimp at h; omega),
          LinearMap.comp_zero, LinearMap.comp_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hlhs0 : ((deconcat k V n).comp ξ).comp (incl k V n m) = 0 := by
        rw [LinearMap.comp_assoc, hξ_incl, lm_comp_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b.1 = 0
        · have hbeq : b = ⟨0, by omega⟩ := Fin.ext hb
          rw [hbeq, ← LinearMap.comp_assoc]
          have hde0 : (deconcat k V n).comp (incl k V n ⟨0, by omega⟩) = 0 := by
            unfold deconcat
            rw [lm_sum_comp, Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro m' _ hm'
              rw [lm_sum_comp]
              refine Finset.sum_eq_zero fun i _ => ?_
              simp only [LinearMap.comp_assoc, proj_incl_ne hm', LinearMap.comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hde0, LinearMap.zero_comp]
        · rw [hξw b m (by omega), LinearMap.comp_zero, LinearMap.comp_zero]
      have hrhs0 : ((TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp
          (deconcat k V n)).comp (incl k V n m) = 0 := by
        rw [LinearMap.comp_assoc, hde_m, LinearMap.add_comp, lm_comp_sum, lm_comp_sum]
        have h1 : ∀ i : Fin m.1, ξ.comp (incl k V n ⟨i.1, Nat.lt_trans i.2 m.2⟩) = 0 := by
          intro i; rw [hξ_incl]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hξw b ⟨i.1, _⟩ (by dsimp; have := i.2; have := m.2; omega), LinearMap.comp_zero]
        have h2 : ∀ i : Fin m.1, ξ.comp (incl k V n ⟨m.1 - 1 - i.1, by omega⟩) = 0 := by
          intro i; rw [hξ_incl]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hξw b ⟨m.1 - 1 - i.1, _⟩ (by dsimp; have := i.2; have := m.2; omega), LinearMap.comp_zero]
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro i _
          rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, h2 i]; ext x; simp
        · intro i _
          rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, h1 i]; ext x; simp
      rw [hlhs0, hrhs0]
  have hid := sum_incl_proj (k := k) (V := V) n
  have : (deconcat k V n).comp ξ =
      (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp (deconcat k V n) :=
    calc (deconcat k V n).comp ξ
      = ((deconcat k V n).comp ξ).comp LinearMap.id := (LinearMap.comp_id _).symm
    _ = ((deconcat k V n).comp ξ).comp (∑ m : Fin n, (incl k V n m).comp (proj k V n m)) := by
        rw [hid]
    _ = ∑ m : Fin n, (((deconcat k V n).comp ξ).comp (incl k V n m)).comp (proj k V n m) := by
        simp only [lm_comp_sum, LinearMap.comp_assoc]
    _ = ∑ m : Fin n,
          (((TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp
            (deconcat k V n)).comp (incl k V n m)).comp (proj k V n m) := by
        refine Finset.sum_congr rfl fun m _ => by rw [hdecomp m]
    _ = ((TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp
          (deconcat k V n)).comp (∑ m : Fin n, (incl k V n m).comp (proj k V n m)) := by
        simp only [lm_comp_sum, LinearMap.comp_assoc]
    _ = (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp (deconcat k V n) := by
        rw [hid, LinearMap.comp_id]
  exact this

private lemma specBarAuto_isBarCoalgAuto {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    IsBarCoalgAuto k V n (specBarAuto k V n hn φ) := by
  set ξ : Module.End k (TCoalg k V n) := specCoderiv k V n hn φ
  have hξw : IsPureWeight ξ (n - 2) := specCoderiv_isPureWeight hn φ
  have hξdec : IsStrictlyDecreasing ξ := fun i j hij => hξw i j (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hde_ξ : (deconcat k V n).comp ξ =
        (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ).comp (deconcat k V n) :=
      specCoderiv_isCoderiv hn φ
    have hξξ : (TensorProduct.map ξ ξ).comp (deconcat k V n) = 0 := by
      unfold deconcat
      rw [lm_comp_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [lm_comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp]
      have hkill : ξ.comp (incl k V n ⟨i.1, Nat.lt_trans i.2 m.2⟩) = 0 ∨
          ξ.comp (incl k V n ⟨m.1 - 1 - i.1, by omega⟩) = 0 := by
        have hξ_incl : ∀ a : Fin n, a.1 < n - 2 → ξ.comp (incl k V n a) = 0 := by
          intro a ha
          have hid := sum_incl_proj (k := k) (V := V) n
          calc ξ.comp (incl k V n a)
              = (LinearMap.id.comp ξ).comp (incl k V n a) := by rw [LinearMap.id_comp]
            _ = (∑ b : Fin n, (incl k V n b).comp (proj k V n b)).comp (ξ.comp (incl k V n a)) := by
                rw [hid, LinearMap.comp_assoc]
            _ = ∑ b : Fin n, (incl k V n b).comp (block ξ b a) := by
                simp only [lm_sum_comp, LinearMap.comp_assoc]; rfl
            _ = 0 := Finset.sum_eq_zero fun b _ => by rw [hξw b a (by omega), LinearMap.comp_zero]
        by_cases hi : i.1 < n - 2
        · exact Or.inl (hξ_incl _ hi)
        · exact Or.inr (hξ_incl _ (by dsimp; have := i.2; have := m.2; omega))
      rcases hkill with h | h <;> (rw [h]; ext x; simp)
    change (deconcat k V n).comp (LinearMap.id + ξ) =
      (TensorProduct.map (LinearMap.id + ξ) (LinearMap.id + ξ)).comp (deconcat k V n)
    have hexp : TensorProduct.map (LinearMap.id + ξ) (LinearMap.id + ξ) =
        LinearMap.id + (TensorProduct.map ξ LinearMap.id + TensorProduct.map LinearMap.id ξ) +
          TensorProduct.map ξ ξ := by
      apply TensorProduct.ext'; intro x y
      simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    rw [hexp, LinearMap.comp_add, LinearMap.comp_id, hde_ξ]
    simp only [LinearMap.add_comp, LinearMap.id_comp, hξξ, add_zero]
  · intro i j hij
    change block (1 + ξ) i j = 0
    rw [block_add, block_one, dif_neg (by intro h; subst h; omega), zero_add]
    exact hξdec i j (by omega)
  · intro i
    change block (1 + ξ) i i = LinearMap.id
    rw [block_add, block_one, dif_pos rfl, hξdec i i (le_refl _), add_zero]

private lemma specBarAuto_intertwine_iff {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (bₙ bₙ' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    let D := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ
    let D' := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ'
    (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ) ↔
      bₙ' - bₙ = hochDiff k V n hn σ b₂ φ := by
  intro D D'
  set ξ : Module.End k (TCoalg k V n) := specCoderiv k V n hn φ
  have hξw : IsPureWeight ξ (n - 2) := specCoderiv_isPureWeight hn φ
  have hξDₙ : ξ * barDiffN k V n hn bₙ = 0 := by
    apply end_ext; intro i j; rw [block_zero]
    exact pureWeight_comp hξw (barDiffN_isPureWeight hn bₙ) i j (by omega)
  have hDₙ'ξ : barDiffN k V n hn bₙ' * ξ = 0 := by
    apply end_ext; intro i j; rw [block_zero]
    exact pureWeight_comp (barDiffN_isPureWeight hn bₙ') hξw i j (by omega)
  have hequiv : (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ) ↔
      barDiffN k V n hn bₙ' - barDiffN k V n hn bₙ = ad ξ (barDiff2 k V n σ b₂) := by
    change (1 + ξ) * (barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ) =
      (barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ') * (1 + ξ) ↔ _
    simp only [add_mul, mul_add, one_mul, mul_one, hξDₙ, hDₙ'ξ, add_zero]
    unfold ad
    constructor
    · intro h
      have hsub := sub_eq_zero.mpr h
      rw [← sub_eq_zero]
      calc barDiffN k V n hn bₙ' - barDiffN k V n hn bₙ -
            (ξ * barDiff2 k V n σ b₂ - barDiff2 k V n σ b₂ * ξ)
          = -(barDiff2 k V n σ b₂ + ξ * barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ -
              (barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ' + barDiff2 k V n σ b₂ * ξ)) := by abel
        _ = 0 := by rw [hsub, neg_zero]
    · intro h
      have hsub := sub_eq_zero.mpr h
      rw [← sub_eq_zero]
      calc barDiff2 k V n σ b₂ + ξ * barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ -
            (barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ' + barDiff2 k V n σ b₂ * ξ)
          = -(barDiffN k V n hn bₙ' - barDiffN k V n hn bₙ -
              (ξ * barDiff2 k V n σ b₂ - barDiff2 k V n σ b₂ * ξ)) := by abel
        _ = 0 := by rw [hsub, neg_zero]
  rw [hequiv]
  have hblocks := specCoderiv_blocks hn φ
  have htop := block_ad_pureWeight_hochDiff hn σ b₂ ξ hξw φ hblocks.1 hblocks.2
  constructor
  · intro h
    have hb := congrArg (fun T => block T ⟨0, by omega⟩ ⟨n - 1, by omega⟩) h
    rw [block_sub, block_barDiffN_top, block_barDiffN_top, htop, ← LinearMap.sub_comp] at hb
    apply LinearMap.ext; intro x
    have hx := congrArg (fun f => f ((TensorPower.cast k V (show n - 1 + 1 = n by omega)).symm x)) hb
    simpa [LinearMap.comp_apply] using hx
  · intro h
    apply end_ext
    intro i j
    by_cases hij : j.1 = i.1 + (n - 1)
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by change i.1 = 0; omega)
      have hj1 : j = ⟨n - 1, by omega⟩ := Fin.ext (by change j.1 = n - 1; omega)
      rw [hi0, hj1]
      rw [block_sub, block_barDiffN_top, block_barDiffN_top, htop, ← LinearMap.sub_comp, h]
    · rw [block_sub, barDiffN_isPureWeight hn bₙ' i j hij, barDiffN_isPureWeight hn bₙ i j hij,
        sub_self]
      have hpw : IsPureWeight (ad ξ (barDiff2 k V n σ b₂)) (n - 1) := by
        have h' := pureWeight_ad hξw (barDiff2_isPureWeight σ b₂)
        rwa [show n - 2 + 1 = n - 1 by omega] at h'
      rw [hpw i j hij]

private lemma part1_main (k V : Type) [CommRing k] [Algebra ℚ k] [AddCommGroup V] [Module k V]
    (n : ℕ) (hn : 3 ≤ n) (σ : V →ₗ[k] V)
    (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (bₙ bₙ' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
    let D := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ
    let D' := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ'
    ((∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
        IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) ↔
     (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
        IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
        (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ))) ∧
    ((∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
        IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) ↔
     (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
        bₙ' - bₙ = hochDiff k V n hn σ b₂ φ)) := by
  intro D D'
  have hgen_to_hoch :
      (∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
        IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) →
      (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
        bₙ' - bₙ = hochDiff k V n hn σ b₂ φ) := by
    rintro ⟨F, hF, hFD⟩
    rcases isBarCoalgAuto_nilLog_coderiv (by omega : 1 ≤ n) hF with ⟨_, hξdec, hexp, hcoderiv⟩
    set ξ : Module.End k (TCoalg k V n) := nilLog ratToEnd n (F - 1)
    have hξpow : ξ ^ n = 0 := strictlyDecreasing_pow_n hξdec
    have hneg_pow : (-ξ) ^ n = 0 := by
      rw [show -ξ = (-1 : Module.End k (TCoalg k V n)) * ξ from (neg_one_mul ξ).symm,
        (Commute.neg_one_left ξ).mul_pow, hξpow, mul_zero]
    have hFinv : F * nilExp ratToEnd n (-ξ) = 1 := by
      rw [← hexp, ← nilExp_add ratToEnd ratToEnd_comm (Commute.neg_right rfl) hξpow hneg_pow,
        add_neg_cancel, nilExp_eq_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [zero_pow hj]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hconj : barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ' =
        ∑ r ∈ Finset.range (2 * n),
          ratToEnd ((r.factorial : ℚ)⁻¹) * (ad ξ)^[r] (barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ) := by
      rw [← nilExp_conj ratToEnd ratToEnd_comm hξpow, hexp]
      change D' = F * D * nilExp ratToEnd n (-ξ)
      have hFD' : F * D = D' * F := hFD
      rw [hFD', mul_assoc, hFinv, mul_one]
    have hind := kaledin_weight_induction hn ξ (barDiff2 k V n σ b₂) (barDiffN k V n hn bₙ)
      (barDiffN k V n hn bₙ') hξdec (barDiff2_isPureWeight σ b₂)
      (barDiffN_isPureWeight hn bₙ) (barDiffN_isPureWeight hn bₙ') hconj
    set φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V :=
      (block ξ ⟨0, by omega⟩ ⟨n - 2, by omega⟩).comp
        (TensorPower.cast k V (show n - 1 = n - 2 + 1 by omega)).toLinearMap
    refine ⟨φ, ?_⟩
    have h0 : block (weightPart ξ (n - 2)) ⟨0, by omega⟩ ⟨n - 2, by omega⟩ =
        φ.comp (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap := by
      rw [block_weightPart, if_pos (by change n - 2 = 0 + (n - 2); omega)]
      simp only [φ, LinearMap.comp_assoc]
      apply LinearMap.ext; intro x; simp
    have h1 : block (weightPart ξ (n - 2)) ⟨1, by omega⟩ ⟨n - 1, by omega⟩ =
        ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
          (((TensorProduct.map φ LinearMap.id).comp
              (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
                ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap))) +
           ((TensorProduct.map LinearMap.id φ).comp
              (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
                ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap)))) := by
      rw [block_weightPart, if_pos (by change n - 1 = 1 + (n - 2); omega)]
      exact coderiv_block_1_top hn ξ hcoderiv
    have htop := block_ad_pureWeight_hochDiff hn σ b₂ (weightPart ξ (n - 2))
      (weightPart_isPureWeight ξ (n - 2)) φ h0 h1
    have hb := congrArg (fun T => block T ⟨0, by omega⟩ ⟨n - 1, by omega⟩) hind
    rw [block_sub, block_barDiffN_top, block_barDiffN_top, htop, ← LinearMap.sub_comp] at hb
    apply LinearMap.ext; intro x
    have hx := congrArg (fun f => f ((TensorPower.cast k V (show n - 1 + 1 = n by omega)).symm x)) hb
    simpa [LinearMap.comp_apply] using hx
  have hhoch_to_spec :
      (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V, bₙ' - bₙ = hochDiff k V n hn σ b₂ φ) →
      (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
        IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
        (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ)) := by
    rintro ⟨φ, hφ⟩
    exact ⟨φ, specBarAuto_isBarCoalgAuto hn φ, (specBarAuto_intertwine_iff hn σ b₂ bₙ bₙ' φ).mpr hφ⟩
  have hspec_to_gen :
      (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
        IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
        (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ)) →
      (∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
        IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) := by
    rintro ⟨φ, h1, h2⟩
    exact ⟨specBarAuto k V n hn φ, h1, h2⟩
  exact ⟨⟨fun h => hhoch_to_spec (hgen_to_hoch h), hspec_to_gen⟩,
    ⟨hgen_to_hoch, fun h => hspec_to_gen (hhoch_to_spec h)⟩⟩

/-! ### Section 4: Characteristic 2 counterexample on `k[x]/(x²)` at `n = 4` -/

private noncomputable def dualNumPsi (k : Type) [CommRing k] :
    ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) :=
  let e1 : ⨂[k]^1 (k × k) ≃ₗ[k] (k × k) := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  let psiBil : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
    LinearMap.mk₂ k (fun x y => (x.2 * y.2, 0))
      (fun x₁ x₂ y => by ext <;> dsimp <;> ring)
      (fun c x y => by ext <;> dsimp <;> ring)
      (fun x y₁ y₂ => by ext <;> dsimp <;> ring)
      (fun c x y => by ext <;> dsimp <;> ring)
  e1.symm.toLinearMap.comp
    ((TensorProduct.lift psiBil).comp
      ((TensorProduct.map e1.toLinearMap e1.toLinearMap).comp
        (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).symm.toLinearMap))

private lemma dualNumMul_tprod {k : Type} [CommRing k] (f : Fin 2 → k × k) :
    dualNumMul k (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun _ : Fin 1 =>
        ((f 0).1 * (f 1).1, (f 0).1 * (f 1).2 + (f 0).2 * (f 1).1)) := by
  unfold dualNumMul
  have hsplit : (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).symm
      (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun _ : Fin 1 => f 0) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun _ : Fin 1 => f 1) := by
    apply (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    change tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => f 0))
      (PiTensorProduct.tprod k (fun _ : Fin 1 => f 1)) = _
    rw [tmul_tprod]
    congr 1; funext i; fin_cases i <;> rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsplit, TensorProduct.map_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  exact (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)).injective
    (by rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_apply_tprod])

private lemma dualNumPsi_tprod {k : Type} [CommRing k] (f : Fin 2 → k × k) :
    dualNumPsi k (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun _ : Fin 1 => ((f 0).2 * (f 1).2, 0)) := by
  unfold dualNumPsi
  have hsplit : (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).symm
      (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun _ : Fin 1 => f 0) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun _ : Fin 1 => f 1) := by
    apply (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    change tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => f 0))
      (PiTensorProduct.tprod k (fun _ : Fin 1 => f 1)) = _
    rw [tmul_tprod]
    congr 1; funext i; fin_cases i <;> rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsplit, TensorProduct.map_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  exact (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)).injective
    (by rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_apply_tprod])

private lemma mulEquiv_symm_tprod {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {a b : ℕ} (f : Fin (a + b) → V) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)).symm
      (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun i : Fin a => f (Fin.castAdd b i)) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : Fin b => f (Fin.natAdd a j)) := by
  apply (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change tmul (PiTensorProduct.tprod k (fun i : Fin a => f (Fin.castAdd b i)))
    (PiTensorProduct.tprod k (fun j : Fin b => f (Fin.natAdd a j))) = _
  rw [tmul_tprod]
  congr 1; ext i
  change Fin.append (fun j : Fin a => f (Fin.castAdd b j)) (fun j : Fin b => f (Fin.natAdd a j)) i = f i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private lemma barDiff2Step_id_tprod {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) {m : ℕ} (f : Fin (m + 2) → V) :
    barDiff2Step k V LinearMap.id b₂ m (PiTensorProduct.tprod k f) =
      ∑ r : Fin (m + 1),
        TensorPower.cast k V (show (r.1 + 1) + (m - r.1) = m + 1 by omega)
          (tmul
            (tmul
              (PiTensorProduct.tprod k (fun i : Fin r.1 => f ⟨i.1, by omega⟩))
              (b₂ (PiTensorProduct.tprod k (fun j : Fin 2 => f ⟨r.1 + j.1, by omega⟩))))
            (PiTensorProduct.tprod k (fun l : Fin (m - r.1) => f ⟨r.1 + 2 + l.1, by omega⟩))) := by
  unfold barDiff2Step
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorPower.cast_tprod,
    mulEquiv_symm_tprod, TensorProduct.map_tmul]
  have hid : tensorPowMap k V LinearMap.id r.1 = LinearMap.id := by
    unfold tensorPowMap
    apply PiTensorProduct.ext; ext g
    simp
  rw [hid, LinearMap.id_apply]
  change TensorPower.cast k V _
    (tmul (tmul (PiTensorProduct.tprod k _) (b₂ (PiTensorProduct.tprod k _))) (PiTensorProduct.tprod k _)) = _
  congr 1

private lemma char2_add_self {k M : Type} [CommRing k] [CharP k 2] [AddCommGroup M] [Module k M]
    (x : M) : x + x = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  calc x + x = (1 : k) • x + (1 : k) • x := by simp
    _ = ((1 : k) + (1 : k)) • x := (add_smul 1 1 x).symm
    _ = (2 : k) • x := by norm_num
    _ = 0 := by rw [h2, zero_smul]

private noncomputable def dualNumPsiSq (k : Type) [CommRing k] :
    ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^2 (k × k) :=
  ((TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).toLinearMap).comp
    ((TensorProduct.map (dualNumPsi k) (dualNumPsi k)).comp
      (TensorPower.mulEquiv (R := k) (M := k × k) (n := 2) (m := 2)).symm.toLinearMap)

private noncomputable def dualNumB4 (k : Type) [CommRing k] :
    ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^1 (k × k) :=
  (dualNumMul k).comp (dualNumPsiSq k)

private noncomputable def dualNumN1 (k : Type) [CommRing k] :
    Module.End k (TCoalg k (k × k) 4) :=
  barDiff2 k (k × k) 4 LinearMap.id (dualNumPsi k)

private noncomputable def dualNumN2 (k : Type) [CommRing k] :
    Module.End k (TCoalg k (k × k) 4) :=
  (incl k (k × k) 4 ⟨1, by omega⟩).comp ((dualNumPsiSq k).comp (proj k (k × k) 4 ⟨3, by omega⟩))

private noncomputable def dualNumF (k : Type) [CommRing k] :
    Module.End k (TCoalg k (k × k) 4) :=
  1 + dualNumN1 k + dualNumN2 k

private lemma dualNumPsiSq_tprod (k : Type) [CommRing k] (f : Fin 4 → k × k) :
    dualNumPsiSq k (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k ![( (f 0).2 * (f 1).2, (0 : k) ), ( (f 2).2 * (f 3).2, (0 : k) )] := by
  simp only [dualNumPsiSq, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [mulEquiv_symm_tprod, TensorProduct.map_tmul]
  simp only [dualNumPsi_tprod]
  change tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => ((f 0).2 * (f 1).2, (0 : k))))
    (PiTensorProduct.tprod k (fun _ : Fin 1 => ((f 2).2 * (f 3).2, (0 : k)))) = _
  rw [tmul_tprod]
  congr 1; funext i; fin_cases i <;> rfl

private lemma dualNumB4_tprod (k : Type) [CommRing k] (f : Fin 4 → k × k) :
    dualNumB4 k (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun _ : Fin 1 =>
        ((f 0).2 * (f 1).2 * ((f 2).2 * (f 3).2), (0 : k))) := by
  simp only [dualNumB4, LinearMap.comp_apply, dualNumPsiSq_tprod, dualNumMul_tprod]
  congr 1; funext i
  apply Prod.ext <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma dualNumN2_isPureWeight (k : Type) [CommRing k] :
    IsPureWeight (dualNumN2 k) 2 := by
  intro i j hij
  change block ((incl k (k × k) 4 ⟨1, by omega⟩).comp ((dualNumPsiSq k).comp (proj k (k × k) 4 ⟨3, by omega⟩))) i j = 0
  rw [block_incl_left]
  split_ifs with h1
  · subst h1
    have hne : (⟨3, by omega⟩ : Fin 4) ≠ j := by
      intro heq; apply hij; have := congrArg Fin.val heq; dsimp at this ⊢; omega
    simp only [LinearMap.comp_assoc, proj_incl_ne hne, LinearMap.comp_zero]
  · rfl

private lemma dualNum_deconcat_tprod2 (k : Type) [CommRing k]
    (hde_m : ∀ a : Fin 4, (deconcat k (k × k) 4).comp (incl k (k × k) 4 a) =
      ∑ i : Fin a.1,
        (TensorProduct.map
            (incl k (k × k) 4 ⟨i.1, Nat.lt_trans i.2 a.2⟩)
            (incl k (k × k) 4 ⟨a.1 - 1 - i.1, by omega⟩)).comp
          (((TensorPower.mulEquiv (R := k) (M := k × k)
              (n := i.1 + 1) (m := a.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
            ((TensorPower.cast k (k × k) (show a.1 + 1 = (i.1 + 1) + (a.1 - 1 - i.1 + 1) by omega)).toLinearMap)))
    (a b : k × k) :
    deconcat k (k × k) 4 (incl k (k × k) 4 ⟨1, by omega⟩ (PiTensorProduct.tprod k ![a, b])) =
      incl k (k × k) 4 ⟨0, by omega⟩ (PiTensorProduct.tprod k (fun _ : Fin 1 => a)) ⊗ₜ[k]
      incl k (k × k) 4 ⟨0, by omega⟩ (PiTensorProduct.tprod k (fun _ : Fin 1 => b)) := by
  have h := congrArg (fun g => g (PiTensorProduct.tprod k ![a, b])) (hde_m ⟨1, by omega⟩)
  simp only [LinearMap.comp_apply, Fin.sum_univ_one,
    Fin.val_zero, LinearEquiv.coe_coe, TensorPower.cast_tprod] at h
  rw [h, mulEquiv_symm_tprod, TensorProduct.map_tmul]
  congr 1
  · congr 1; congr 1; funext i; fin_cases i; rfl
  · congr 1; congr 1; funext i; fin_cases i; rfl

private lemma dualNum_deconcat_tprod3 (k : Type) [CommRing k]
    (hde_m : ∀ a : Fin 4, (deconcat k (k × k) 4).comp (incl k (k × k) 4 a) =
      ∑ i : Fin a.1,
        (TensorProduct.map
            (incl k (k × k) 4 ⟨i.1, Nat.lt_trans i.2 a.2⟩)
            (incl k (k × k) 4 ⟨a.1 - 1 - i.1, by omega⟩)).comp
          (((TensorPower.mulEquiv (R := k) (M := k × k)
              (n := i.1 + 1) (m := a.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
            ((TensorPower.cast k (k × k) (show a.1 + 1 = (i.1 + 1) + (a.1 - 1 - i.1 + 1) by omega)).toLinearMap)))
    (a b c : k × k) :
    deconcat k (k × k) 4 (incl k (k × k) 4 ⟨2, by omega⟩ (PiTensorProduct.tprod k ![a, b, c])) =
      incl k (k × k) 4 ⟨0, by omega⟩ (PiTensorProduct.tprod k (fun _ : Fin 1 => a)) ⊗ₜ[k]
        incl k (k × k) 4 ⟨1, by omega⟩ (PiTensorProduct.tprod k ![b, c]) +
      incl k (k × k) 4 ⟨1, by omega⟩ (PiTensorProduct.tprod k ![a, b]) ⊗ₜ[k]
        incl k (k × k) 4 ⟨0, by omega⟩ (PiTensorProduct.tprod k (fun _ : Fin 1 => c)) := by
  have h := congrArg (fun g => g (PiTensorProduct.tprod k ![a, b, c])) (hde_m ⟨2, by omega⟩)
  simp only [LinearMap.comp_apply, Fin.sum_univ_two, LinearMap.add_apply,
    Fin.val_zero, Fin.val_one, LinearEquiv.coe_coe, TensorPower.cast_tprod] at h
  rw [h, mulEquiv_symm_tprod, mulEquiv_symm_tprod, TensorProduct.map_tmul, TensorProduct.map_tmul]
  congr 1
  · congr 1
    · congr 1; congr 1; funext i; fin_cases i; rfl
    · congr 1; congr 1; funext i; fin_cases i <;> rfl
  · congr 1
    · congr 1; congr 1; funext i; fin_cases i <;> rfl
    · congr 1; congr 1; funext i; fin_cases i; rfl

private lemma dualNum_deconcat_tprod4 (k : Type) [CommRing k]
    (hde_m : ∀ a : Fin 4, (deconcat k (k × k) 4).comp (incl k (k × k) 4 a) =
      ∑ i : Fin a.1,
        (TensorProduct.map
            (incl k (k × k) 4 ⟨i.1, Nat.lt_trans i.2 a.2⟩)
            (incl k (k × k) 4 ⟨a.1 - 1 - i.1, by omega⟩)).comp
          (((TensorPower.mulEquiv (R := k) (M := k × k)
              (n := i.1 + 1) (m := a.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
            ((TensorPower.cast k (k × k) (show a.1 + 1 = (i.1 + 1) + (a.1 - 1 - i.1 + 1) by omega)).toLinearMap)))
    (f : Fin 4 → k × k) :
    deconcat k (k × k) 4 (incl k (k × k) 4 ⟨3, by omega⟩ (PiTensorProduct.tprod k f)) =
      incl k (k × k) 4 ⟨0, by omega⟩ (PiTensorProduct.tprod k (fun _ : Fin 1 => f 0)) ⊗ₜ[k]
        incl k (k × k) 4 ⟨2, by omega⟩ (PiTensorProduct.tprod k ![f 1, f 2, f 3]) +
      incl k (k × k) 4 ⟨1, by omega⟩ (PiTensorProduct.tprod k ![f 0, f 1]) ⊗ₜ[k]
        incl k (k × k) 4 ⟨1, by omega⟩ (PiTensorProduct.tprod k ![f 2, f 3]) +
      incl k (k × k) 4 ⟨2, by omega⟩ (PiTensorProduct.tprod k ![f 0, f 1, f 2]) ⊗ₜ[k]
        incl k (k × k) 4 ⟨0, by omega⟩ (PiTensorProduct.tprod k (fun _ : Fin 1 => f 3)) := by
  have h := congrArg (fun g => g (PiTensorProduct.tprod k f)) (hde_m ⟨3, by omega⟩)
  simp only [LinearMap.comp_apply, Fin.sum_univ_three, LinearMap.add_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, LinearEquiv.coe_coe, TensorPower.cast_tprod] at h
  rw [h, mulEquiv_symm_tprod, mulEquiv_symm_tprod, mulEquiv_symm_tprod,
    TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
  congr 1
  · congr 1
    · congr 1
      · congr 1; congr 1; funext i; fin_cases i; rfl
      · congr 1; congr 1; funext i; fin_cases i <;> rfl
    · congr 1
      · congr 1; congr 1; funext i; fin_cases i <;> rfl
      · congr 1; congr 1; funext i; fin_cases i <;> rfl
  · congr 1
    · congr 1; congr 1; funext i; fin_cases i <;> rfl
    · congr 1; congr 1; funext i; fin_cases i; rfl

private lemma dualNumF_deconcat_3 (k : Type) [CommRing k]
    (hde_m : ∀ a : Fin 4, (deconcat k (k × k) 4).comp (incl k (k × k) 4 a) =
      ∑ i : Fin a.1,
        (TensorProduct.map
            (incl k (k × k) 4 ⟨i.1, Nat.lt_trans i.2 a.2⟩)
            (incl k (k × k) 4 ⟨a.1 - 1 - i.1, by omega⟩)).comp
          (((TensorPower.mulEquiv (R := k) (M := k × k)
              (n := i.1 + 1) (m := a.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
            ((TensorPower.cast k (k × k) (show a.1 + 1 = (i.1 + 1) + (a.1 - 1 - i.1 + 1) by omega)).toLinearMap)))
    (hF0 : (dualNumF k).comp (incl k (k × k) 4 ⟨0, by omega⟩) = incl k (k × k) 4 ⟨0, by omega⟩)
    (hF1 : (dualNumF k).comp (incl k (k × k) 4 ⟨1, by omega⟩) =
      incl k (k × k) 4 ⟨1, by omega⟩ + (incl k (k × k) 4 ⟨0, by omega⟩).comp (dualNumPsi k))
    (hF2 : (dualNumF k).comp (incl k (k × k) 4 ⟨2, by omega⟩) =
      incl k (k × k) 4 ⟨2, by omega⟩ +
        (incl k (k × k) 4 ⟨1, by omega⟩).comp (barDiff2Step k (k × k) LinearMap.id (dualNumPsi k) 1))
    (hF3 : (dualNumF k).comp (incl k (k × k) 4 ⟨3, by omega⟩) =
      incl k (k × k) 4 ⟨3, by omega⟩ +
        (incl k (k × k) 4 ⟨2, by omega⟩).comp (barDiff2Step k (k × k) LinearMap.id (dualNumPsi k) 2) +
        (incl k (k × k) 4 ⟨1, by omega⟩).comp (dualNumPsiSq k)) :
    ((deconcat k (k × k) 4).comp (dualNumF k)).comp (incl k (k × k) 4 ⟨3, by omega⟩) =
    ((TensorProduct.map (dualNumF k) (dualNumF k)).comp (deconcat k (k × k) 4)).comp (incl k (k × k) 4 ⟨3, by omega⟩) := by
  set ψ₂ : ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumPsi k
  set ψ₂sq : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^2 (k × k) := dualNumPsiSq k
  have hψ₂sq_tprod : ∀ f : Fin 4 → k × k,
      ψ₂sq (PiTensorProduct.tprod k f) =
        PiTensorProduct.tprod k ![( (f 0).2 * (f 1).2, (0 : k) ), ( (f 2).2 * (f 3).2, (0 : k) )] :=
    dualNumPsiSq_tprod k
  set F : Module.End k (TCoalg k (k × k) 4) := dualNumF k
  apply PiTensorProduct.ext; ext f; dsimp at f
  have hF0' : ∀ u : ⨂[k]^1 (k × k), F (incl k (k × k) 4 ⟨0, by omega⟩ u) = incl k (k × k) 4 ⟨0, by omega⟩ u :=
    fun u => congrArg (fun g => g u) hF0
  have hF1' : ∀ u : ⨂[k]^2 (k × k), F (incl k (k × k) 4 ⟨1, by omega⟩ u) =
      incl k (k × k) 4 ⟨1, by omega⟩ u + incl k (k × k) 4 ⟨0, by omega⟩ (ψ₂ u) :=
    fun u => congrArg (fun g => g u) hF1
  have hF2' : ∀ u : ⨂[k]^3 (k × k), F (incl k (k × k) 4 ⟨2, by omega⟩ u) =
      incl k (k × k) 4 ⟨2, by omega⟩ u +
        incl k (k × k) 4 ⟨1, by omega⟩ (barDiff2Step k (k × k) LinearMap.id ψ₂ 1 u) :=
    fun u => congrArg (fun g => g u) hF2
  have hF3' : ∀ u : ⨂[k]^4 (k × k), F (incl k (k × k) 4 ⟨3, by omega⟩ u) =
      incl k (k × k) 4 ⟨3, by omega⟩ u +
        incl k (k × k) 4 ⟨2, by omega⟩ (barDiff2Step k (k × k) LinearMap.id ψ₂ 2 u) +
        incl k (k × k) 4 ⟨1, by omega⟩ (ψ₂sq u) :=
    fun u => congrArg (fun g => g u) hF3
  have hstep2 : barDiff2Step k (k × k) LinearMap.id ψ₂ 2 (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k ![((f 0).2 * (f 1).2, (0 : k)), f 2, f 3] +
      PiTensorProduct.tprod k ![f 0, ((f 1).2 * (f 2).2, (0 : k)), f 3] +
      PiTensorProduct.tprod k ![f 0, f 1, ((f 2).2 * (f 3).2, (0 : k))] := by
    rw [barDiff2Step_id_tprod, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ψ₂, dualNumPsi_tprod,
      tmul_tprod, TensorPower.cast_tprod]
    congr 1; congr 1
    · congr 1; funext i; fin_cases i <;> rfl
    · congr 1; funext i; fin_cases i <;> rfl
    · congr 1; funext i; fin_cases i <;> rfl
  have hstep1_012 : barDiff2Step k (k × k) LinearMap.id ψ₂ 1 (PiTensorProduct.tprod k ![f 0, f 1, f 2]) =
      PiTensorProduct.tprod k ![((f 0).2 * (f 1).2, (0 : k)), f 2] +
      PiTensorProduct.tprod k ![f 0, ((f 1).2 * (f 2).2, (0 : k))] := by
    rw [barDiff2Step_id_tprod, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ψ₂, dualNumPsi_tprod,
      tmul_tprod, TensorPower.cast_tprod]
    congr 1
    · congr 1; funext i; fin_cases i <;> rfl
    · congr 1; funext i; fin_cases i <;> rfl
  have hstep1_123 : barDiff2Step k (k × k) LinearMap.id ψ₂ 1 (PiTensorProduct.tprod k ![f 1, f 2, f 3]) =
      PiTensorProduct.tprod k ![((f 1).2 * (f 2).2, (0 : k)), f 3] +
      PiTensorProduct.tprod k ![f 1, ((f 2).2 * (f 3).2, (0 : k))] := by
    rw [barDiff2Step_id_tprod, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ψ₂, dualNumPsi_tprod,
      tmul_tprod, TensorPower.cast_tprod]
    congr 1
    · congr 1; funext i; fin_cases i <;> rfl
    · congr 1; funext i; fin_cases i <;> rfl
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    hF3', hstep2, hψ₂sq_tprod, map_add,
    dualNum_deconcat_tprod4 k hde_m, dualNum_deconcat_tprod3 k hde_m, dualNum_deconcat_tprod2 k hde_m,
    TensorProduct.map_tmul, hF0', hF1', hF2', hstep1_012, hstep1_123,
    ψ₂, TensorProduct.add_tmul, TensorProduct.tmul_add]
  rw [dualNumPsi_tprod, dualNumPsi_tprod]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

private lemma dualNumF_isBarCoalgAuto (k : Type) [CommRing k] :
    IsBarCoalgAuto k (k × k) 4 (dualNumF k) := by
  set ψ₂ : ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumPsi k
  set ψ₂sq : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^2 (k × k) := dualNumPsiSq k
  have hψ₂sq_tprod : ∀ f : Fin 4 → k × k,
      ψ₂sq (PiTensorProduct.tprod k f) =
        PiTensorProduct.tprod k ![( (f 0).2 * (f 1).2, (0 : k) ), ( (f 2).2 * (f 3).2, (0 : k) )] :=
    dualNumPsiSq_tprod k
  set N₁ : Module.End k (TCoalg k (k × k) 4) := dualNumN1 k
  set N₂ : Module.End k (TCoalg k (k × k) 4) := dualNumN2 k
  set F : Module.End k (TCoalg k (k × k) 4) := dualNumF k
  have hN₁w : IsPureWeight N₁ 1 := barDiff2_isPureWeight LinearMap.id ψ₂
  have hN₂w : IsPureWeight N₂ 2 := dualNumN2_isPureWeight k
  have hFdef : F = 1 + N₁ + N₂ := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Verify deconcat ∘ F = (F ⊗ F) ∘ deconcat on each incl m (m : Fin 4)
    have hde_on : ∀ m : Fin 4,
        ((deconcat k (k × k) 4).comp F).comp (incl k (k × k) 4 m) =
        ((TensorProduct.map F F).comp (deconcat k (k × k) 4)).comp (incl k (k × k) 4 m) := by
      intro m
      have hF_incl : ∀ a : Fin 4, F.comp (incl k (k × k) 4 a) =
          ∑ b : Fin 4, (incl k (k × k) 4 b).comp (block F b a) := by
        intro a
        have hid := sum_incl_proj (k := k) (V := k × k) 4
        calc F.comp (incl k (k × k) 4 a)
            = (LinearMap.id.comp F).comp (incl k (k × k) 4 a) := by rw [LinearMap.id_comp]
          _ = (∑ b : Fin 4, (incl k (k × k) 4 b).comp (proj k (k × k) 4 b)).comp
                (F.comp (incl k (k × k) 4 a)) := by rw [hid, LinearMap.comp_assoc]
          _ = ∑ b : Fin 4, (incl k (k × k) 4 b).comp (block F b a) := by
              simp only [lm_sum_comp, LinearMap.comp_assoc]; rfl
      have hde_m : ∀ a : Fin 4, (deconcat k (k × k) 4).comp (incl k (k × k) 4 a) =
          ∑ i : Fin a.1,
            (TensorProduct.map
                (incl k (k × k) 4 ⟨i.1, Nat.lt_trans i.2 a.2⟩)
                (incl k (k × k) 4 ⟨a.1 - 1 - i.1, by omega⟩)).comp
              (((TensorPower.mulEquiv (R := k) (M := k × k)
                  (n := i.1 + 1) (m := a.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
                ((TensorPower.cast k (k × k) (show a.1 + 1 = (i.1 + 1) + (a.1 - 1 - i.1 + 1) by omega)).toLinearMap)) := by
        intro a
        unfold deconcat
        rw [lm_sum_comp, Finset.sum_eq_single a]
        · rw [lm_sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
        · intro a' _ ha'
          rw [lm_sum_comp]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp only [LinearMap.comp_assoc, proj_incl_ne ha', LinearMap.comp_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hF0 : F.comp (incl k (k × k) 4 ⟨0, by omega⟩) = incl k (k × k) 4 ⟨0, by omega⟩ := by
        rw [hF_incl, Finset.sum_eq_single ⟨0, by omega⟩]
        · have b00 : block F ⟨0, by omega⟩ ⟨0, by omega⟩ = LinearMap.id := by
            rw [hFdef]; simp [block_add, block_one,
              hN₁w (0 : Fin 4) (0 : Fin 4) (by decide),
              hN₂w (0 : Fin 4) (0 : Fin 4) (by decide)]
          rw [b00, LinearMap.comp_id]
        · intro b _ hb
          have h0 : block F b ⟨0, by omega⟩ = 0 := by
            rw [show F = 1 + N₁ + N₂ from rfl, block_add, block_add, block_one, dif_neg hb,
              hN₁w b ⟨0, by omega⟩ (by dsimp; omega),
              hN₂w b ⟨0, by omega⟩ (by dsimp; omega), add_zero, add_zero]
          rw [h0, LinearMap.comp_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hF1 : F.comp (incl k (k × k) 4 ⟨1, by omega⟩) =
          incl k (k × k) 4 ⟨1, by omega⟩ + (incl k (k × k) 4 ⟨0, by omega⟩).comp ψ₂ := by
        rw [hF_incl, Fin.sum_univ_four]
        have b0 : block F (0 : Fin 4) (1 : Fin 4) = ψ₂ := by
          rw [hFdef]; simp [block_add, block_one, N₁, dualNumN1, ψ₂, block_barDiff2, barDiff2Step_zero,
            TensorPower.cast_refl, hN₂w (0 : Fin 4) (1 : Fin 4) (by decide)]
        have b1 : block F (1 : Fin 4) (1 : Fin 4) = LinearMap.id := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (1 : Fin 4) (1 : Fin 4) (by decide),
            hN₂w (1 : Fin 4) (1 : Fin 4) (by decide)]
        have b2 : block F (2 : Fin 4) (1 : Fin 4) = 0 := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (2 : Fin 4) (1 : Fin 4) (by decide),
            hN₂w (2 : Fin 4) (1 : Fin 4) (by decide)]
        have b3 : block F (3 : Fin 4) (1 : Fin 4) = 0 := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (3 : Fin 4) (1 : Fin 4) (by decide),
            hN₂w (3 : Fin 4) (1 : Fin 4) (by decide)]
        change (incl k (k × k) 4 0).comp (block F 0 1) +
          (incl k (k × k) 4 1).comp (block F 1 1) +
          (incl k (k × k) 4 2).comp (block F 2 1) +
          (incl k (k × k) 4 3).comp (block F 3 1) = _
        rw [b0, b1, b2, b3]; simp [add_comm]
      have hF2 : F.comp (incl k (k × k) 4 ⟨2, by omega⟩) =
          incl k (k × k) 4 ⟨2, by omega⟩ +
            (incl k (k × k) 4 ⟨1, by omega⟩).comp (barDiff2Step k (k × k) LinearMap.id ψ₂ 1) := by
        rw [hF_incl, Fin.sum_univ_four]
        have b0 : block F (0 : Fin 4) (2 : Fin 4) = 0 := by
          have hN202 : block N₂ (0 : Fin 4) (2 : Fin 4) = 0 := by
            change block ((incl k (k × k) 4 ⟨1, by omega⟩).comp _) _ _ = 0
            rw [block_incl_left, dif_neg (by decide)]
          rw [hFdef]; simp [block_add, block_one, hN₁w (0 : Fin 4) (2 : Fin 4) (by decide), hN202]
        have b1 : block F (1 : Fin 4) (2 : Fin 4) = barDiff2Step k (k × k) LinearMap.id ψ₂ 1 := by
          rw [hFdef]; simp [block_add, block_one, N₁, dualNumN1, ψ₂, block_barDiff2, TensorPower.cast_refl,
            hN₂w (1 : Fin 4) (2 : Fin 4) (by decide)]
        have b2 : block F (2 : Fin 4) (2 : Fin 4) = LinearMap.id := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (2 : Fin 4) (2 : Fin 4) (by decide),
            hN₂w (2 : Fin 4) (2 : Fin 4) (by decide)]
        have b3 : block F (3 : Fin 4) (2 : Fin 4) = 0 := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (3 : Fin 4) (2 : Fin 4) (by decide),
            hN₂w (3 : Fin 4) (2 : Fin 4) (by decide)]
        change (incl k (k × k) 4 0).comp (block F 0 2) +
          (incl k (k × k) 4 1).comp (block F 1 2) +
          (incl k (k × k) 4 2).comp (block F 2 2) +
          (incl k (k × k) 4 3).comp (block F 3 2) = _
        rw [b0, b1, b2, b3]; simp [add_comm]
      have hF3 : F.comp (incl k (k × k) 4 ⟨3, by omega⟩) =
          incl k (k × k) 4 ⟨3, by omega⟩ +
            (incl k (k × k) 4 ⟨2, by omega⟩).comp (barDiff2Step k (k × k) LinearMap.id ψ₂ 2) +
            (incl k (k × k) 4 ⟨1, by omega⟩).comp ψ₂sq := by
        rw [hF_incl, Fin.sum_univ_four]
        have b0 : block F (0 : Fin 4) (3 : Fin 4) = 0 := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (0 : Fin 4) (3 : Fin 4) (by decide),
            hN₂w (0 : Fin 4) (3 : Fin 4) (by decide)]
        have b1 : block F (1 : Fin 4) (3 : Fin 4) = ψ₂sq := by
          have hN213 : block N₂ (1 : Fin 4) (3 : Fin 4) = ψ₂sq := by
            change block ((incl k (k × k) 4 (1 : Fin 4)).comp (ψ₂sq.comp (proj k (k × k) 4 (3 : Fin 4)))) (1 : Fin 4) (3 : Fin 4) = ψ₂sq
            rw [block_incl_left, dif_pos rfl]
            simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
          rw [show F = 1 + N₁ + N₂ from rfl, block_add, block_add, block_one,
            dif_neg (by decide), hN₁w (1 : Fin 4) (3 : Fin 4) (by decide), hN213, zero_add, zero_add]
        have b2 : block F (2 : Fin 4) (3 : Fin 4) = barDiff2Step k (k × k) LinearMap.id ψ₂ 2 := by
          rw [hFdef]; simp [block_add, block_one, N₁, dualNumN1, ψ₂, block_barDiff2, TensorPower.cast_refl,
            hN₂w (2 : Fin 4) (3 : Fin 4) (by decide)]
        have b3 : block F (3 : Fin 4) (3 : Fin 4) = LinearMap.id := by
          rw [hFdef]; simp [block_add, block_one, hN₁w (3 : Fin 4) (3 : Fin 4) (by decide),
            hN₂w (3 : Fin 4) (3 : Fin 4) (by decide)]
        change (incl k (k × k) 4 0).comp (block F 0 3) +
          (incl k (k × k) 4 1).comp (block F 1 3) +
          (incl k (k × k) 4 2).comp (block F 2 3) +
          (incl k (k × k) 4 3).comp (block F 3 3) = _
        rw [b0, b1, b2, b3]; simp only [LinearMap.comp_zero, zero_add, LinearMap.comp_id]; ac_rfl
      fin_cases m
      · -- m = 0
        rw [LinearMap.comp_assoc, hF0, LinearMap.comp_assoc, hde_m]
        simp
      · -- m = 1
        rw [LinearMap.comp_assoc, hF1, LinearMap.comp_add, ← LinearMap.comp_assoc,
          hde_m ⟨0, by omega⟩]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_comp, add_zero]
        rw [LinearMap.comp_assoc, hde_m ⟨1, by omega⟩]
        simp only [Fin.sum_univ_one]
        simp only [Fin.val_zero, Nat.sub_zero]
        conv_rhs => rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hF0]
      · -- m = 2
        apply PiTensorProduct.ext; ext f; dsimp at f
        rw [LinearMap.comp_assoc, hF2, LinearMap.comp_add, LinearMap.comp_assoc, hde_m ⟨2, by omega⟩]
        rw [← LinearMap.comp_assoc, hde_m ⟨1, by omega⟩]
        have hF0' : ∀ u : ⨂[k]^1 (k × k), F (incl k (k × k) 4 ⟨0, by omega⟩ u) = incl k (k × k) 4 ⟨0, by omega⟩ u :=
          fun u => congrArg (fun g => g u) hF0
        have hF1' : ∀ u : ⨂[k]^2 (k × k), F (incl k (k × k) 4 ⟨1, by omega⟩ u) =
            incl k (k × k) 4 ⟨1, by omega⟩ u + incl k (k × k) 4 ⟨0, by omega⟩ (ψ₂ u) :=
          fun u => congrArg (fun g => g u) hF1
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
          Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Nat.sub_zero,
          LinearEquiv.coe_coe, TensorPower.cast_refl, LinearEquiv.refl_apply, mulEquiv_symm_tprod,
          TensorProduct.map_tmul, barDiff2Step_id_tprod, map_add, hF0', hF1',
          TensorProduct.add_tmul, TensorProduct.tmul_add, ψ₂, dualNumPsi_tprod]
        rw [Fin.sum_univ_two]
        have hsplit1 : ∀ a b : k × k,
            (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).symm
              (tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => a))
                (PiTensorProduct.tprod k (fun _ : Fin 1 => b))) =
            PiTensorProduct.tprod k (fun _ : Fin 1 => a) ⊗ₜ[k]
              PiTensorProduct.tprod k (fun _ : Fin 1 => b) := by
          intro a b
          exact (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).symm_apply_apply
            (PiTensorProduct.tprod k (fun _ : Fin 1 => a) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => b))
        have hc0 :
            tmul (tmul (PiTensorProduct.tprod k (fun i : Fin 0 => f ⟨i.1, by omega⟩))
              (PiTensorProduct.tprod k (fun _ : Fin 1 => ((f ⟨0 + 0, by omega⟩).2 * (f ⟨0 + 1, by omega⟩).2, (0 : k)))))
              (PiTensorProduct.tprod k (fun l : Fin 1 => f ⟨0 + 2 + l.1, by omega⟩)) =
            tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => ((f 0).2 * (f 1).2, (0 : k))))
              (PiTensorProduct.tprod k (fun _ : Fin 1 => f 2)) := by
          rw [tmul_tprod, tmul_tprod, tmul_tprod]
          congr 1; funext i; fin_cases i <;> rfl
        have hc1 :
            tmul (tmul (PiTensorProduct.tprod k (fun i : Fin 1 => f ⟨i.1, by omega⟩))
              (PiTensorProduct.tprod k (fun _ : Fin 1 => ((f ⟨1 + 0, by omega⟩).2 * (f ⟨1 + 1, by omega⟩).2, (0 : k)))))
              (PiTensorProduct.tprod k (fun l : Fin 0 => f ⟨1 + 2 + l.1, by omega⟩)) =
            tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => f 0))
              (PiTensorProduct.tprod k (fun _ : Fin 1 => ((f 1).2 * (f 2).2, (0 : k)))) := by
          rw [tmul_tprod, tmul_tprod, tmul_tprod]
          congr 1; funext i; fin_cases i <;> rfl
        simp only [Fin.val_zero, Fin.val_one, TensorPower.cast_refl, LinearEquiv.refl_apply]
        rw [hc0, hc1, map_add, hsplit1, hsplit1, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
        have hfin : (fun i : Fin 2 => f (Fin.castAdd 1 i)) = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
        have hfin' : (fun j : Fin 2 => f (Fin.natAdd 1 j)) = ![f 1, f 2] := by funext i; fin_cases i <;> rfl
        have hfin0 : (fun i : Fin 1 => f (Fin.castAdd 2 i)) = fun _ : Fin 1 => f 0 := by funext i; fin_cases i; rfl
        have hfin2 : (fun j : Fin 1 => f (Fin.natAdd 2 j)) = fun _ : Fin 1 => f 2 := by funext i; fin_cases i; rfl
        simp only [hfin, hfin', hfin0, hfin2]
        rw [dualNumPsi_tprod, dualNumPsi_tprod]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        abel
      · -- m = 3
        exact dualNumF_deconcat_3 k hde_m hF0 hF1 hF2 hF3
    have hid := sum_incl_proj (k := k) (V := k × k) 4
    calc (deconcat k (k × k) 4).comp F
        = ((deconcat k (k × k) 4).comp F).comp (∑ m : Fin 4, (incl k (k × k) 4 m).comp (proj k (k × k) 4 m)) := by
            rw [hid, LinearMap.comp_id]
      _ = ∑ m : Fin 4, (((deconcat k (k × k) 4).comp F).comp (incl k (k × k) 4 m)).comp (proj k (k × k) 4 m) := by
            simp only [lm_comp_sum, LinearMap.comp_assoc]
      _ = ∑ m : Fin 4, (((TensorProduct.map F F).comp (deconcat k (k × k) 4)).comp (incl k (k × k) 4 m)).comp (proj k (k × k) 4 m) := by
            refine Finset.sum_congr rfl fun m _ => by rw [hde_on m]
      _ = ((TensorProduct.map F F).comp (deconcat k (k × k) 4)).comp
            (∑ m : Fin 4, (incl k (k × k) 4 m).comp (proj k (k × k) 4 m)) := by
            simp only [lm_comp_sum, LinearMap.comp_assoc]
      _ = (TensorProduct.map F F).comp (deconcat k (k × k) 4) := by
            rw [hid, LinearMap.comp_id]
  · intro i j hij
    change block (1 + N₁ + N₂) i j = 0
    rw [block_add, block_add, block_one, dif_neg (by intro h; subst h; omega),
      hN₁w i j (by omega), hN₂w i j (by omega), zero_add, zero_add]
  · intro i
    change block (1 + N₁ + N₂) i i = LinearMap.id
    rw [block_add, block_add, block_one, dif_pos rfl,
      hN₁w i i (by omega), hN₂w i i (by omega), add_zero, add_zero]

private lemma dualNumF_intertwine (k : Type) [CommRing k] [CharP k 2] :
    (dualNumF k).comp (barDiff2 k (k × k) 4 LinearMap.id (dualNumMul k)) =
      (barDiff2 k (k × k) 4 LinearMap.id (dualNumMul k) +
        barDiffN k (k × k) 4 (by omega) (dualNumB4 k)).comp (dualNumF k) := by
  set ψ₂ : ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumPsi k
  set b₂ : ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumMul k
  set ψ₂sq : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^2 (k × k) := dualNumPsiSq k
  set b₄' : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumB4 k
  set N₁ : Module.End k (TCoalg k (k × k) 4) := dualNumN1 k
  set N₂ : Module.End k (TCoalg k (k × k) 4) := dualNumN2 k
  set F : Module.End k (TCoalg k (k × k) 4) := dualNumF k
  have hN₁w : IsPureWeight N₁ 1 := barDiff2_isPureWeight LinearMap.id ψ₂
  have hN₂w : IsPureWeight N₂ 2 := dualNumN2_isPureWeight k
  set D₂ : Module.End k (TCoalg k (k × k) 4) := barDiff2 k (k × k) 4 LinearMap.id b₂
  set D₄' : Module.End k (TCoalg k (k × k) 4) := barDiffN k (k × k) 4 (by omega) b₄'
  have hD₂w : IsPureWeight D₂ 1 := barDiff2_isPureWeight LinearMap.id b₂
  have hD₄'w : IsPureWeight D₄' 3 := barDiffN_isPureWeight (by omega) b₄'
  have hN₂D₂ : N₂ * D₂ = 0 := by
    apply end_ext; intro i j; rw [block_zero]
    by_cases hij : j.1 = i.1 + 3
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by change i.1 = 0; omega)
      have hj3 : j = ⟨3, by omega⟩ := Fin.ext (by change j.1 = 3; omega)
      rw [hi0, hj3, block_comp, Fin.sum_univ_four]
      have hN20 : ∀ r : Fin 4, block N₂ ⟨0, by omega⟩ r = 0 := fun r => by
        change block ((incl k (k × k) 4 (1 : Fin 4)).comp _) (0 : Fin 4) r = 0
        rw [block_incl_left, dif_neg (by decide)]
      rw [hN20 0, hN20 1, hN20 2, hN20 3]
      simp only [LinearMap.zero_comp, add_zero]
    · exact pureWeight_comp hN₂w hD₂w i j hij
  have hD₄'N₁ : D₄' * N₁ = 0 := by
    apply end_ext; intro i j; rw [block_zero]
    exact pureWeight_comp hD₄'w hN₁w i j (by omega)
  have hD₄'N₂ : D₄' * N₂ = 0 := by
    apply end_ext; intro i j; rw [block_zero]
    exact pureWeight_comp hD₄'w hN₂w i j (by omega)
  change (1 + N₁ + N₂) * D₂ = (D₂ + D₄') * (1 + N₁ + N₂)
  simp only [add_mul, mul_add, one_mul, mul_one, hN₂D₂, hD₄'N₁, hD₄'N₂, add_zero]
  have hcomm1 : N₁ * D₂ = D₂ * N₁ := by
    apply end_ext; intro i j
    by_cases hij : j.1 = i.1 + 2
    · fin_cases i <;> fin_cases j <;> try (dsimp at hij; omega)
      · -- (0, 2)
        rw [block_comp, block_comp, Finset.sum_eq_single (1 : Fin 4),
          Finset.sum_eq_single (1 : Fin 4)]
        · change (block N₁ 0 1).comp (block D₂ 1 2) = (block D₂ 0 1).comp (block N₁ 1 2)
          simp [N₁, dualNumN1, D₂, block_barDiff2, barDiff2Step_zero, TensorPower.cast_refl]
          apply PiTensorProduct.ext; ext f
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, barDiff2Step_id_tprod]
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, map_add, b₂, dualNumMul_tprod, dualNumPsi_tprod,
            tmul_tprod, TensorPower.cast_tprod]
          rw [dualNumPsi_tprod, dualNumPsi_tprod, dualNumMul_tprod, dualNumMul_tprod]
          have hL :
              PiTensorProduct.tprod k (fun _ : Fin 1 =>
                (((f 0).1 * (f 1).2 + (f 0).2 * (f 1).1) * (f 2).2, (0 : k))) +
              PiTensorProduct.tprod k (fun _ : Fin 1 =>
                ((f 0).2 * ((f 1).1 * (f 2).2 + (f 1).2 * (f 2).1), (0 : k))) =
              PiTensorProduct.tprod k (fun _ : Fin 1 =>
                (((f 0).2 * (f 1).2) * (f 2).1, ((f 0).2 * (f 1).2) * (f 2).2)) +
              PiTensorProduct.tprod k (fun _ : Fin 1 =>
                ((f 0).1 * ((f 1).2 * (f 2).2), (f 0).2 * ((f 1).2 * (f 2).2))) := by
            have hadd : ∀ a b : k × k,
                PiTensorProduct.tprod k (fun _ : Fin 1 => a) +
                PiTensorProduct.tprod k (fun _ : Fin 1 => b) =
                PiTensorProduct.tprod k (fun _ : Fin 1 => a + b) := by
              intro a b
              apply (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)).injective
              simp [map_add]
            rw [hadd, hadd]
            congr 1; funext _; apply Prod.ext
            · dsimp
              have h2 : (f 0).2 * (f 1).1 * (f 2).2 + (f 0).2 * (f 1).1 * (f 2).2 = 0 :=
                char2_add_self (k := k) _
              calc ((f 0).1 * (f 1).2 + (f 0).2 * (f 1).1) * (f 2).2 +
                    (f 0).2 * ((f 1).1 * (f 2).2 + (f 1).2 * (f 2).1)
                  = (f 0).2 * (f 1).2 * (f 2).1 + (f 0).1 * ((f 1).2 * (f 2).2) +
                      ((f 0).2 * (f 1).1 * (f 2).2 + (f 0).2 * (f 1).1 * (f 2).2) := by ring
                _ = (f 0).2 * (f 1).2 * (f 2).1 + (f 0).1 * ((f 1).2 * (f 2).2) := by
                    rw [h2, add_zero]
            · dsimp
              have h2 : (f 0).2 * (f 1).2 * (f 2).2 + (f 0).2 * (f 1).2 * (f 2).2 = 0 :=
                char2_add_self (k := k) _
              rw [add_zero]
              symm
              calc (f 0).2 * (f 1).2 * (f 2).2 + (f 0).2 * ((f 1).2 * (f 2).2)
                  = (f 0).2 * (f 1).2 * (f 2).2 + (f 0).2 * (f 1).2 * (f 2).2 := by ring
                _ = 0 := h2
          convert hL using 2
          · rfl
          · rfl
          · congr 1; funext _; apply Prod.ext
            · rfl
            · change (f 0).2 * (f 1).2 * (f 2).2 + 0 * (f 2).1 = (f 0).2 * (f 1).2 * (f 2).2; ring
          · congr 1; funext _; apply Prod.ext
            · rfl
            · change (f 0).1 * 0 + (f 0).2 * ((f 1).2 * (f 2).2) = (f 0).2 * ((f 1).2 * (f 2).2); ring
        · intro r _ hr
          dsimp
          rw [hD₂w 0 r (by intro h; apply hr; exact Fin.ext (by dsimp at h ⊢; omega)),
            LinearMap.zero_comp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro r _ hr
          dsimp
          rw [hN₁w 0 r (by intro h; apply hr; exact Fin.ext (by dsimp at h ⊢; omega)),
            LinearMap.zero_comp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · -- (1, 3)
        rw [block_comp, block_comp, Finset.sum_eq_single (2 : Fin 4),
          Finset.sum_eq_single (2 : Fin 4)]
        · change (block N₁ 1 2).comp (block D₂ 2 3) = (block D₂ 1 2).comp (block N₁ 2 3)
          simp [N₁, dualNumN1, D₂, block_barDiff2, TensorPower.cast_refl]
          apply PiTensorProduct.ext; ext f
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
          rw [barDiff2Step_id_tprod, barDiff2Step_id_tprod, Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, map_add, b₂, dualNumMul_tprod,
            dualNumPsi_tprod, tmul_tprod, TensorPower.cast_tprod]
          simp only [barDiff2Step_id_tprod]
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
            Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, dualNumMul_tprod, dualNumPsi_tprod,
            tmul_tprod, TensorPower.cast_tprod]
          -- Both sides expand into 6 pure tensors of length 2; the 2 middle pairs cancel by char 2,
          -- and the outer pairs match via the (0, 2) cocycle identity!
          let m01 : k × k := ((f 0).1 * (f 1).1, (f 0).1 * (f 1).2 + (f 0).2 * (f 1).1)
          let m12 : k × k := ((f 1).1 * (f 2).1, (f 1).1 * (f 2).2 + (f 1).2 * (f 2).1)
          let m23 : k × k := ((f 2).1 * (f 3).1, (f 2).1 * (f 3).2 + (f 2).2 * (f 3).1)
          let p01 : k × k := ((f 0).2 * (f 1).2, 0)
          let p12 : k × k := ((f 1).2 * (f 2).2, 0)
          let p23 : k × k := ((f 2).2 * (f 3).2, 0)
          have haddL : ∀ a₁ a₂ b : k × k,
              PiTensorProduct.tprod k ![a₁, b] + PiTensorProduct.tprod k ![a₂, b] =
              PiTensorProduct.tprod k ![a₁ + a₂, b] := by
            intro a₁ a₂ b
            have h := (PiTensorProduct.tprod k).map_update_add ![a₁, b] (0 : Fin 2) a₁ a₂
            convert h.symm using 2 <;> (congr 1; funext i; fin_cases i <;> rfl)
          have haddR : ∀ a b₁ b₂ : k × k,
              PiTensorProduct.tprod k ![a, b₁] + PiTensorProduct.tprod k ![a, b₂] =
              PiTensorProduct.tprod k ![a, b₁ + b₂] := by
            intro a b₁ b₂
            have h := (PiTensorProduct.tprod k).map_update_add ![a, b₁] (1 : Fin 2) b₁ b₂
            convert h.symm using 2 <;> (congr 1; funext i; fin_cases i <;> rfl)
          have hcoc1 :
              ((m01.2 * (f 2).2, (0 : k)) : k × k) + (((f 0).2 * m12.2, (0 : k)) : k × k) =
              ((p01.1 * (f 2).1, p01.1 * (f 2).2 + p01.2 * (f 2).1) : k × k) +
              (((f 0).1 * p12.1, (f 0).1 * p12.2 + (f 0).2 * p12.1) : k × k) := by
            apply Prod.ext <;> dsimp [m01, m12, p01, p12]
            · have h2 := char2_add_self (k := k) ((f 0).2 * (f 1).1 * (f 2).2)
              calc ((f 0).1 * (f 1).2 + (f 0).2 * (f 1).1) * (f 2).2 +
                    (f 0).2 * ((f 1).1 * (f 2).2 + (f 1).2 * (f 2).1)
                  = (f 0).2 * (f 1).2 * (f 2).1 + (f 0).1 * ((f 1).2 * (f 2).2) +
                    ((f 0).2 * (f 1).1 * (f 2).2 + (f 0).2 * (f 1).1 * (f 2).2) := by ring
                _ = (f 0).2 * (f 1).2 * (f 2).1 + (f 0).1 * ((f 1).2 * (f 2).2) := by rw [h2, add_zero]
            · have h2 := char2_add_self (k := k) ((f 0).2 * (f 1).2 * (f 2).2)
              rw [add_zero]
              symm
              calc (f 0).2 * (f 1).2 * (f 2).2 + 0 * (f 2).1 + ((f 0).1 * 0 + (f 0).2 * ((f 1).2 * (f 2).2))
                  = (f 0).2 * (f 1).2 * (f 2).2 + (f 0).2 * (f 1).2 * (f 2).2 := by ring
                _ = 0 := h2
          have hcoc2 :
              ((m12.2 * (f 3).2, (0 : k)) : k × k) + (((f 1).2 * m23.2, (0 : k)) : k × k) =
              ((p12.1 * (f 3).1, p12.1 * (f 3).2 + p12.2 * (f 3).1) : k × k) +
              (((f 1).1 * p23.1, (f 1).1 * p23.2 + (f 1).2 * p23.1) : k × k) := by
            apply Prod.ext <;> dsimp [m12, m23, p12, p23]
            · have h2 := char2_add_self (k := k) ((f 1).2 * (f 2).1 * (f 3).2)
              calc ((f 1).1 * (f 2).2 + (f 1).2 * (f 2).1) * (f 3).2 +
                    (f 1).2 * ((f 2).1 * (f 3).2 + (f 2).2 * (f 3).1)
                  = (f 1).2 * (f 2).2 * (f 3).1 + (f 1).1 * ((f 2).2 * (f 3).2) +
                    ((f 1).2 * (f 2).1 * (f 3).2 + (f 1).2 * (f 2).1 * (f 3).2) := by ring
                _ = (f 1).2 * (f 2).2 * (f 3).1 + (f 1).1 * ((f 2).2 * (f 3).2) := by rw [h2, add_zero]
            · have h2 := char2_add_self (k := k) ((f 1).2 * (f 2).2 * (f 3).2)
              rw [add_zero]
              symm
              calc (f 1).2 * (f 2).2 * (f 3).2 + 0 * (f 3).1 + ((f 1).1 * 0 + (f 1).2 * ((f 2).2 * (f 3).2))
                  = (f 1).2 * (f 2).2 * (f 3).2 + (f 1).2 * (f 2).2 * (f 3).2 := by ring
                _ = 0 := h2
          have hnorm :
              PiTensorProduct.tprod k ![(m01.2 * (f 2).2, (0 : k)), f 3] +
                PiTensorProduct.tprod k ![m01, p23] +
              (PiTensorProduct.tprod k ![((f 0).2 * m12.2, (0 : k)), f 3] +
                PiTensorProduct.tprod k ![f 0, (m12.2 * (f 3).2, (0 : k))]) +
              (PiTensorProduct.tprod k ![p01, m23] +
                PiTensorProduct.tprod k ![f 0, ((f 1).2 * m23.2, (0 : k))]) =
              PiTensorProduct.tprod k ![(p01.1 * (f 2).1, p01.1 * (f 2).2 + p01.2 * (f 2).1), f 3] +
                PiTensorProduct.tprod k ![p01, m23] +
              (PiTensorProduct.tprod k ![((f 0).1 * p12.1, (f 0).1 * p12.2 + (f 0).2 * p12.1), f 3] +
                PiTensorProduct.tprod k ![f 0, (p12.1 * (f 3).1, p12.1 * (f 3).2 + p12.2 * (f 3).1)]) +
              (PiTensorProduct.tprod k ![m01, p23] +
                PiTensorProduct.tprod k ![f 0, ((f 1).1 * p23.1, (f 1).1 * p23.2 + (f 1).2 * p23.1)]) := by
            have hL1 : PiTensorProduct.tprod k ![(m01.2 * (f 2).2, (0 : k)), f 3] +
                PiTensorProduct.tprod k ![((f 0).2 * m12.2, (0 : k)), f 3] =
                PiTensorProduct.tprod k ![(p01.1 * (f 2).1, p01.1 * (f 2).2 + p01.2 * (f 2).1), f 3] +
                PiTensorProduct.tprod k ![((f 0).1 * p12.1, (f 0).1 * p12.2 + (f 0).2 * p12.1), f 3] := by
              rw [haddL, haddL, hcoc1]
            have hR1 : PiTensorProduct.tprod k ![f 0, (m12.2 * (f 3).2, (0 : k))] +
                PiTensorProduct.tprod k ![f 0, ((f 1).2 * m23.2, (0 : k))] =
                PiTensorProduct.tprod k ![f 0, (p12.1 * (f 3).1, p12.1 * (f 3).2 + p12.2 * (f 3).1)] +
                PiTensorProduct.tprod k ![f 0, ((f 1).1 * p23.1, (f 1).1 * p23.2 + (f 1).2 * p23.1)] := by
              rw [haddR, haddR, hcoc2]
            calc _ = (PiTensorProduct.tprod k ![(m01.2 * (f 2).2, (0 : k)), f 3] +
                      PiTensorProduct.tprod k ![((f 0).2 * m12.2, (0 : k)), f 3]) +
                    (PiTensorProduct.tprod k ![f 0, (m12.2 * (f 3).2, (0 : k))] +
                      PiTensorProduct.tprod k ![f 0, ((f 1).2 * m23.2, (0 : k))]) +
                    PiTensorProduct.tprod k ![m01, p23] + PiTensorProduct.tprod k ![p01, m23] := by abel
              _ = _ := by rw [hL1, hR1]; abel
          convert hnorm using 4 <;> (congr 1; funext i; fin_cases i <;> rfl)
        · intro r _ hr
          dsimp
          rw [hD₂w 1 r (by intro h; apply hr; exact Fin.ext (by dsimp at h ⊢; omega)),
            LinearMap.zero_comp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro r _ hr
          dsimp
          rw [hN₁w 1 r (by intro h; apply hr; exact Fin.ext (by dsimp at h ⊢; omega)),
            LinearMap.zero_comp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [pureWeight_comp hN₁w hD₂w i j hij, pureWeight_comp hD₂w hN₁w i j hij]
  have hD₂N₂ : D₂ * N₂ + D₄' = 0 := by
    have hEq : D₂ * N₂ = D₄' := by
      apply end_ext; intro i j
      by_cases hij : j.1 = i.1 + 3
      · have hi0 : i = (0 : Fin 4) := Fin.ext (by change i.1 = 0; omega)
        have hj3 : j = (3 : Fin 4) := Fin.ext (by change j.1 = 3; omega)
        rw [hi0, hj3, block_comp, Finset.sum_eq_single (1 : Fin 4)]
        · have hD201 : block D₂ (0 : Fin 4) (1 : Fin 4) = b₂ := by
            simp [D₂, block_barDiff2, barDiff2Step_zero, TensorPower.cast_refl]
          have hN213 : block N₂ (1 : Fin 4) (3 : Fin 4) = ψ₂sq := by
            change block ((incl k (k × k) 4 (1 : Fin 4)).comp (ψ₂sq.comp (proj k (k × k) 4 (3 : Fin 4)))) (1 : Fin 4) (3 : Fin 4) = ψ₂sq
            rw [block_incl_left, dif_pos rfl]
            simp only [LinearMap.comp_assoc, proj_incl_self, LinearMap.comp_id]
          have hD4'03 : block D₄' (0 : Fin 4) (3 : Fin 4) = b₄' := by
            have h := block_barDiffN_top (k := k) (V := k × k) (n := 4) (by omega) b₄'
            simpa [D₄', TensorPower.cast_refl] using h
          rw [hD201, hN213, hD4'03]; rfl
        · intro r _ hr
          rw [hD₂w 0 r (by intro h; apply hr; exact Fin.ext (by dsimp at h ⊢; omega)),
            LinearMap.zero_comp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [pureWeight_comp hD₂w hN₂w i j hij, hD₄'w i j hij]
    rw [hEq]
    exact char2_add_self (k := k) D₄'
  rw [hcomm1]
  calc D₂ + D₂ * N₁ = D₂ + D₂ * N₁ + (D₂ * N₂ + D₄') := by rw [hD₂N₂, add_zero]
    _ = D₂ + D₄' + D₂ * N₁ + D₂ * N₂ := by abel

private lemma dualNumB4_not_coboundary (k : Type) [CommRing k] [Nontrivial k] [CharP k 2] :
    ∀ φ : ⨂[k]^3 (k × k) →ₗ[k] ⨂[k]^1 (k × k),
      dualNumB4 k ≠ hochDiff k (k × k) 4 (by omega) LinearMap.id (dualNumMul k) φ := by
  set b₂ : ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumMul k
  set b₄' : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^1 (k × k) := dualNumB4 k
  have hb₄'_tprod : ∀ f : Fin 4 → k × k,
      b₄' (PiTensorProduct.tprod k f) =
        PiTensorProduct.tprod k (fun _ : Fin 1 =>
          ((f 0).2 * (f 1).2 * ((f 2).2 * (f 3).2), (0 : k))) := dualNumB4_tprod k
  intro φ hφ
  set x : k × k := (0, 1)
  set t4 : ⨂[k]^4 (k × k) := PiTensorProduct.tprod k (fun _ : Fin 4 => x)
  have heval := congrArg (fun f => (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)) (f t4)) hφ
  have hlhs : (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)) (b₄' t4) = (1, 0) := by
    rw [hb₄'_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
    simp [x]
  have hrhs : (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1))
      (hochDiff k (k × k) 4 (by omega) LinearMap.id b₂ φ t4) = (0, 0) := by
    unfold hochDiff
    have hstep0 : barDiff2Step k (k × k) LinearMap.id b₂ 2 t4 = 0 := by
      rw [barDiff2Step_id_tprod]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hb0 : b₂ (PiTensorProduct.tprod k (fun _ : Fin 2 => x)) = 0 := by
        rw [show b₂ = dualNumMul k from rfl, dualNumMul_tprod]
        have hz : ((x.1 * x.1, x.1 * x.2 + x.2 * x.1) : k × k) = 0 := by simp [x]
        rw [hz]
        exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin 1) rfl
      have harg : (fun j : Fin 2 => (fun _ : Fin 4 => x) ⟨r.1 + j.1, by omega⟩) =
          (fun _ : Fin 2 => x) := rfl
      rw [harg, hb0]
      have htm0 : ∀ {a b : ℕ} (u : ⨂[k]^a (k × k)), tmul u (0 : ⨂[k]^b (k × k)) = 0 := fun u => by
        change (TensorPower.mulEquiv (R := k) (M := k × k) (n := _) (m := _)) (u ⊗ₜ[k] 0) = 0
        simp
      have htm0' : ∀ {a b : ℕ} (v : ⨂[k]^b (k × k)), tmul (0 : ⨂[k]^a (k × k)) v = 0 := fun v => by
        change (TensorPower.mulEquiv (R := k) (M := k × k) (n := _) (m := _)) (0 ⊗ₜ[k] v) = 0
        simp
      rw [htm0, htm0', map_zero]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorPower.cast_refl, LinearEquiv.refl_apply, hstep0, map_zero, zero_sub]
    have hsplitL : (TensorPower.mulEquiv (R := k) (M := k × k) (n := 3) (m := 1)).symm t4 =
        PiTensorProduct.tprod k (fun _ : Fin 3 => x) ⊗ₜ[k]
          PiTensorProduct.tprod k (fun _ : Fin 1 => x) := mulEquiv_symm_tprod _
    have hsplitR : (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 3)).symm t4 =
        PiTensorProduct.tprod k (fun _ : Fin 1 => x) ⊗ₜ[k]
          PiTensorProduct.tprod k (fun _ : Fin 3 => x) := mulEquiv_symm_tprod _
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.refl_apply, hsplitL, hsplitR, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, map_neg]
    set u : k × k := PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)
      (φ (PiTensorProduct.tprod k (fun _ : Fin 3 => x)))
    have hu : φ (PiTensorProduct.tprod k (fun _ : Fin 3 => x)) =
        PiTensorProduct.tprod k (fun _ : Fin 1 => u) :=
      (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)).injective
        (by rw [PiTensorProduct.subsingletonEquiv_apply_tprod])
    rw [hu]
    change -(PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)
      (b₂ (tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => u)) (PiTensorProduct.tprod k (fun _ : Fin 1 => x)))) +
      PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)
      (b₂ (tmul (PiTensorProduct.tprod k (fun _ : Fin 1 => x)) (PiTensorProduct.tprod k (fun _ : Fin 1 => u))))) = (0, 0)
    rw [tmul_tprod, tmul_tprod,
      show b₂ = dualNumMul k from rfl, dualNumMul_tprod, dualNumMul_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
    have hcomm :
        ((u.1 * x.1, u.1 * x.2 + u.2 * x.1) : k × k) =
        ((x.1 * u.1, x.1 * u.2 + x.2 * u.1) : k × k) := by
      ext <;> dsimp <;> ring
    have heq0 :
        (((Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => x) 0).1 *
            (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => x) 1).1,
          (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => x) 0).1 *
            (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => x) 1).2 +
          (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => x) 0).2 *
            (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => x) 1).1) : k × k) =
        ((u.1 * x.1, u.1 * x.2 + u.2 * x.1) : k × k) := rfl
    have heq1 :
        (((Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) 0).1 *
            (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) 1).1,
          (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) 0).1 *
            (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) 1).2 +
          (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) 0).2 *
            (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) 1).1) : k × k) =
        ((x.1 * u.1, x.1 * u.2 + x.2 * u.1) : k × k) := rfl
    rw [heq0, heq1, ← hcomm, char2_add_self (k := k), neg_zero]
    rfl
  rw [hlhs, hrhs] at heval
  have h10 : (1 : k) = 0 := congrArg Prod.fst heval
  exact one_ne_zero h10


private lemma part2_char2_counterexample (k : Type) [CommRing k] [Nontrivial k] [CharP k 2] :
    ∃ b₄' : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^1 (k × k),
      (∃ F : TCoalg k (k × k) 4 →ₗ[k] TCoalg k (k × k) 4,
        IsBarCoalgAuto k (k × k) 4 F ∧
        F.comp (barDiff2 k (k × k) 4 LinearMap.id (dualNumMul k)) =
          (barDiff2 k (k × k) 4 LinearMap.id (dualNumMul k) +
            barDiffN k (k × k) 4 (by omega) b₄').comp F) ∧
      (∀ φ : ⨂[k]^3 (k × k) →ₗ[k] ⨂[k]^1 (k × k),
        b₄' ≠ hochDiff k (k × k) 4 (by omega) LinearMap.id (dualNumMul k) φ) :=
  ⟨dualNumB4 k, ⟨dualNumF k, dualNumF_isBarCoalgAuto k, dualNumF_intertwine k⟩,
    dualNumB4_not_coboundary k⟩

end OMA.S_mo_455578.Proof

theorem OMA.solution : type_of% @OMA.S_mo_455578.main :=
  ⟨OMA.S_mo_455578.Proof.part1_main, OMA.S_mo_455578.Proof.part2_char2_counterexample⟩
