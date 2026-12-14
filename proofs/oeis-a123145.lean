import OMAStatements.S_oeis_a123145

open PowerSeries
namespace OMA.P_oeis_a123145

open OMA.S_oeis_a123145

/-- Product `∏_{j=0}^{m-1} (4*(k+j) + 1)` over `ℚ`. -/
private def prod4 (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => prod4 k m * (4 * ((k + m : ℕ) : ℚ) + 1)

private lemma prod4_ne_zero (k m : ℕ) : prod4 k m ≠ 0 := by
  induction m with
  | zero => exact one_ne_zero
  | succ m ih =>
      unfold prod4
      apply mul_ne_zero ih
      positivity

private lemma prod4_shift (k m : ℕ) :
    (4 * (k : ℚ) + 1) * prod4 (k + 1) m = prod4 k (m + 1) := by
  induction m with
  | zero =>
      simp [prod4]
  | succ m ih =>
      have h1 : ((k + 1 + m : ℕ) : ℚ) = ((k + (m + 1) : ℕ) : ℚ) := by
        congr 1; omega
      change (4 * (k : ℚ) + 1) * (prod4 (k + 1) m * (4 * ((k + 1 + m : ℕ) : ℚ) + 1)) =
        prod4 k (m + 1) * (4 * ((k + (m + 1) : ℕ) : ℚ) + 1)
      rw [h1, ← mul_assoc, ih]

/-- Explicit power series solution `G_sol k` to the 5-step continued fraction. -/
private def G_sol (k : ℕ) : PowerSeries ℚ :=
  mk (fun n =>
    match n with
    | 0 => 1
    | n + 1 => (prod4 k (n / 4 + 1))⁻¹)

private lemma G_sol_coeff_zero (k : ℕ) : coeff 0 (G_sol k) = 1 := by
  simp [G_sol]

private lemma G_sol_coeff_succ (k n : ℕ) :
    coeff (n + 1) (G_sol k) = (prod4 k (n / 4 + 1))⁻¹ := by
  simp [G_sol]

/-- Telescoping identity satisfied by any solution of `IsCF123145`:
`(G k - 1) * C (4*k + 1) = X + X^2 + X^3 + X^4 * G (k + 1)`. -/
private lemma cf_telescope {G : ℕ → PowerSeries ℚ} (hG : IsCF123145 G) (k : ℕ) :
    (G k - 1) * C (4 * (k : ℚ) + 1) =
      X + X ^ 2 + X ^ 3 +
        X ^ 4 * G (k + 1) := by
  rcases hG k with ⟨_, D1, D2, D3, D4, hD4_0, hD3_0, hD2_0, _, h4, h3, h2, h1, h0⟩
  have hG1_0 : coeff 0 (G (k + 1)) = 1 := (hG (k + 1)).1
  have hunit_G1 : IsUnit (G (k + 1)) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, hG1_0]
    exact isUnit_one
  have hunit_D4 : IsUnit D4 := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, hD4_0]
    exact isUnit_one
  have hunit_D3 : IsUnit D3 := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, hD3_0]
    exact isUnit_one
  have hunit_D2 : IsUnit D2 := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, hD2_0]
    exact isUnit_one
  -- Step 1: D3 * (1 + X * G(k+1)) = 1 + X + X^2 * G(k+1)
  have e3 : D3 * (1 + X * G (k + 1)) =
      1 + X + X ^ 2 * G (k + 1) := by
    have h := congrArg (· * G (k + 1)) h3
    have h4' : D4 * G (k + 1) = 1 + X * G (k + 1) := by
      rw [h4]; ring
    calc D3 * (1 + X * G (k + 1))
        = D3 * (D4 * G (k + 1)) := by rw [h4']
      _ = D3 * D4 * G (k + 1) := by ring
      _ = ((1 + X) * D4 - X) * G (k + 1) := h
      _ = (1 + X) * (D4 * G (k + 1)) - X * G (k + 1) := by ring
      _ = (1 + X) * (1 + X * G (k + 1)) - X * G (k + 1) := by
            rw [h4']
      _ = 1 + X + X ^ 2 * G (k + 1) := by ring
  -- Step 2: D2 * (1 + X + X^2 * G(k+1)) = 1 + X + X^2 + X^3 * G(k+1)
  have e2 : D2 * (1 + X + X ^ 2 * G (k + 1)) =
      1 + X + X ^ 2 + X ^ 3 * G (k + 1) := by
    have h := congrArg (· * (1 + X * G (k + 1))) h2
    calc D2 * (1 + X + X ^ 2 * G (k + 1))
        = D2 * (D3 * (1 + X * G (k + 1))) := by rw [e3]
      _ = D2 * D3 * (1 + X * G (k + 1)) := by ring
      _ = ((1 + X) * D3 - X) * (1 + X * G (k + 1)) := h
      _ = (1 + X) * (D3 * (1 + X * G (k + 1))) -
            X * (1 + X * G (k + 1)) := by ring
      _ = (1 + X) * (1 + X + X ^ 2 * G (k + 1)) -
            X * (1 + X * G (k + 1)) := by rw [e3]
      _ = 1 + X + X ^ 2 + X ^ 3 * G (k + 1) := by ring
  -- Step 3: D1 * (1 + X + X^2 + X^3 * G(k+1)) = C (4*k + 1)
  have e1 : D1 * (1 + X + X ^ 2 + X ^ 3 * G (k + 1)) =
      C (4 * (k : ℚ) + 1) := by
    have h := congrArg (· * (1 + X + X ^ 2 * G (k + 1))) h1
    calc D1 * (1 + X + X ^ 2 + X ^ 3 * G (k + 1))
        = D1 * (D2 * (1 + X + X ^ 2 * G (k + 1))) := by rw [e2]
      _ = D1 * D2 * (1 + X + X ^ 2 * G (k + 1)) := by ring
      _ = C (4 * (k : ℚ) + 1) * (D2 - X) *
            (1 + X + X ^ 2 * G (k + 1)) := h
      _ = C (4 * (k : ℚ) + 1) *
            (D2 * (1 + X + X ^ 2 * G (k + 1)) -
              X * (1 + X + X ^ 2 * G (k + 1))) := by ring
      _ = C (4 * (k : ℚ) + 1) *
            ((1 + X + X ^ 2 + X ^ 3 * G (k + 1)) -
              X * (1 + X + X ^ 2 * G (k + 1))) := by rw [e2]
      _ = C (4 * (k : ℚ) + 1) := by ring
  -- Step 4: Multiply (G k - 1) * D1 = X by (1 + X + X^2 + X^3 * G(k+1))
  have h := congrArg (· * (1 + X + X ^ 2 + X ^ 3 * G (k + 1))) h0
  calc (G k - 1) * C (4 * (k : ℚ) + 1)
      = (G k - 1) * (D1 * (1 + X + X ^ 2 + X ^ 3 * G (k + 1))) := by
          rw [e1]
    _ = (G k - 1) * D1 * (1 + X + X ^ 2 + X ^ 3 * G (k + 1)) := by
          ring
    _ = X * (1 + X + X ^ 2 + X ^ 3 * G (k + 1)) := h
    _ = X + X ^ 2 + X ^ 3 + X ^ 4 * G (k + 1) := by
          ring

/-- Coefficient-wise recurrence from `cf_telescope`. -/
private lemma coeff_of_telescope {G : ℕ → PowerSeries ℚ}
    (htel : ∀ k, (G k - 1) * C (4 * (k : ℚ) + 1) =
      X + X ^ 2 + X ^ 3 + X ^ 4 * G (k + 1))
    (k n : ℕ) :
    coeff (n + 1) (G k) =
      if n < 3 then (4 * (k : ℚ) + 1)⁻¹
      else coeff (n - 3) (G (k + 1)) / (4 * (k : ℚ) + 1) := by
  have hc := congrArg (coeff (n + 1)) (htel k)
  rw [mul_comm, coeff_C_mul, map_sub, coeff_one,
      if_neg (Nat.succ_ne_zero n), sub_zero] at hc
  have hne : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hX1 : coeff (n + 1) (X : PowerSeries ℚ) = if n = 0 then 1 else 0 := by
    rw [coeff_X]; by_cases h : n = 0 <;> simp [h]
  have hX2 : coeff (n + 1) ((X : PowerSeries ℚ) ^ 2) =
      if n = 1 then 1 else 0 := by
    rw [coeff_X_pow]; by_cases h : n = 1 <;> simp [h]
  have hX3 : coeff (n + 1) ((X : PowerSeries ℚ) ^ 3) =
      if n = 2 then 1 else 0 := by
    rw [coeff_X_pow]; by_cases h : n = 2 <;> simp [h]
  have hX4 : coeff (n + 1) ((X : PowerSeries ℚ) ^ 4 * G (k + 1)) =
      if n < 3 then 0 else coeff (n - 3) (G (k + 1)) := by
    rw [coeff_X_pow_mul']
    by_cases h : n < 3
    · have hlt : ¬ (4 ≤ n + 1) := by omega
      simp [h, hlt]
    · have hge : 4 ≤ n + 1 := by omega
      have hsub : n + 1 - 4 = n - 3 := by omega
      simp [h, hge, hsub]
  simp only [map_add] at hc
  rw [hX1, hX2, hX3, hX4] at hc
  by_cases hn : n < 3
  · rw [if_pos hn]
    have hsum : (if n = 0 then (1 : ℚ) else 0) + (if n = 1 then 1 else 0) +
        (if n = 2 then 1 else 0) + (if n < 3 then 0 else coeff (n - 3) (G (k + 1))) = 1 := by
      interval_cases n <;> simp
    rw [hsum] at hc
    exact eq_inv_of_mul_eq_one_right hc
  · rw [if_neg hn]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg hn, zero_add] at hc
    rw [eq_div_iff hne, mul_comm]
    exact hc

/-- `G_sol` satisfies the same telescoping equation. -/
private lemma G_sol_telescope (k : ℕ) :
    (G_sol k - 1) * C (4 * (k : ℚ) + 1) =
      X + X ^ 2 + X ^ 3 +
        X ^ 4 * G_sol (k + 1) := by
  apply ext; intro m
  cases m with
  | zero =>
      rw [mul_comm, coeff_C_mul, map_sub, G_sol_coeff_zero,
          coeff_one, if_pos rfl, sub_self, mul_zero]
      simp
  | succ n =>
      rw [mul_comm, coeff_C_mul, map_sub, G_sol_coeff_succ,
          coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero]
      simp only [map_add]
      have hX1 : coeff (n + 1) (X : PowerSeries ℚ) = if n = 0 then 1 else 0 := by
        rw [coeff_X]; by_cases h : n = 0 <;> simp [h]
      have hX2 : coeff (n + 1) ((X : PowerSeries ℚ) ^ 2) =
          if n = 1 then 1 else 0 := by
        rw [coeff_X_pow]; by_cases h : n = 1 <;> simp [h]
      have hX3 : coeff (n + 1) ((X : PowerSeries ℚ) ^ 3) =
          if n = 2 then 1 else 0 := by
        rw [coeff_X_pow]; by_cases h : n = 2 <;> simp [h]
      have hX4 : coeff (n + 1) ((X : PowerSeries ℚ) ^ 4 * G_sol (k + 1)) =
          if n < 3 then 0 else coeff (n - 3) (G_sol (k + 1)) := by
        rw [coeff_X_pow_mul']
        by_cases h : n < 3
        · have hlt : ¬ (4 ≤ n + 1) := by omega
          simp [h, hlt]
        · have hge : 4 ≤ n + 1 := by omega
          have hsub : n + 1 - 4 = n - 3 := by omega
          simp [h, hge, hsub]
      rw [hX1, hX2, hX3, hX4]
      have hne : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
      by_cases hn : n < 3
      · have hdiv : n / 4 = 0 := by omega
        have hsum : (if n = 0 then (1 : ℚ) else 0) + (if n = 1 then 1 else 0) +
            (if n = 2 then 1 else 0) + (if n < 3 then 0 else coeff (n - 3) (G_sol (k + 1))) = 1 := by
          interval_cases n <;> simp
        rw [hdiv, hsum]
        simp [prod4, mul_inv_cancel₀ hne]
      · have h0 : n ≠ 0 := by omega
        have h1 : n ≠ 1 := by omega
        have h2 : n ≠ 2 := by omega
        simp only [if_neg h0, if_neg h1, if_neg h2, if_neg hn, zero_add]
        by_cases hn3 : n = 3
        · subst hn3
          simp [G_sol_coeff_zero, prod4, mul_inv_cancel₀ hne]
        · have hm : n - 3 = (n - 4) + 1 := by omega
          rw [hm, G_sol_coeff_succ]
          have hdiv : n / 4 = (n - 4) / 4 + 1 := by omega
          rw [hdiv, ← prod4_shift k ((n - 4) / 4 + 1), mul_inv,
              ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Uniqueness: any `G` satisfying `IsCF123145 G` equals `G_sol`. -/
private lemma cf_unique {G : ℕ → PowerSeries ℚ} (hG : IsCF123145 G) :
    ∀ n k, coeff n (G k) = coeff n (G_sol k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero =>
          rw [(hG k).1, G_sol_coeff_zero]
      | succ n =>
          rw [coeff_of_telescope (cf_telescope hG) k n,
              coeff_of_telescope G_sol_telescope k n]
          by_cases hn : n < 3
          · simp [hn]
          · simp only [if_neg hn]
            have hlt : n - 3 < n + 1 := by omega
            rw [ih (n - 3) hlt (k + 1)]

/-- Formula for `a123145 (n + 1)` in terms of `prod4 0`. -/
private lemma a123145_eq_factorial_div_prod4 (n : ℕ) :
    (a123145 (n + 1) : ℚ) * prod4 0 (n / 4 + 1) = (Nat.factorial (n + 1) : ℚ) := by
  induction n with
  | zero =>
      simp [a123145, prod4]
  | succ n ih =>
      change (a123145 (n + 2) : ℚ) * prod4 0 ((n + 1) / 4 + 1) =
        (Nat.factorial (n + 2) : ℚ)
      unfold a123145
      by_cases hmod : (n + 2) % 4 = 1
      · rw [if_pos hmod]
        have hdiv : (n + 1) / 4 = n / 4 + 1 := by omega
        have hval : 4 * (0 + (n / 4 + 1)) + 1 = n + 2 := by omega
        rw [hdiv]
        change (a123145 (n + 1) : ℚ) * (prod4 0 (n / 4 + 1) * (4 * ((0 + (n / 4 + 1) : ℕ) : ℚ) + 1)) =
          (Nat.factorial (n + 2) : ℚ)
        have hcast : (4 * ((0 + (n / 4 + 1) : ℕ) : ℚ) + 1) = ((n + 2 : ℕ) : ℚ) := by
          exact_mod_cast hval
        rw [← mul_assoc, ih, hcast, show Nat.factorial (n + 2) = (n + 2) * Nat.factorial (n + 1) from Nat.factorial_succ (n + 1)]
        push_cast; ring
      · rw [if_neg hmod]
        have hdiv : (n + 1) / 4 = n / 4 := by omega
        rw [hdiv, Nat.cast_mul, mul_assoc, ih, show Nat.factorial (n + 2) = (n + 2) * Nat.factorial (n + 1) from Nat.factorial_succ (n + 1)]
        push_cast; ring

end OMA.P_oeis_a123145

theorem OMA.solution : type_of% @OMA.S_oeis_a123145.main := by
  intro G hG
  have hG0 : G 0 = OMA.P_oeis_a123145.G_sol 0 := by
    apply ext; intro n
    exact OMA.P_oeis_a123145.cf_unique hG n 0
  rw [hG0]
  apply ext; intro n
  rw [coeff_derivative, coeff_mk,
      OMA.P_oeis_a123145.G_sol_coeff_succ]
  have hfac : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hp : OMA.P_oeis_a123145.prod4 0 (n / 4 + 1) ≠ 0 :=
    OMA.P_oeis_a123145.prod4_ne_zero 0 (n / 4 + 1)
  have hrel := OMA.P_oeis_a123145.a123145_eq_factorial_div_prod4 n
  rw [Nat.factorial_succ] at hrel
  push_cast at hrel
  field_simp [hfac, hp]
  linarith
