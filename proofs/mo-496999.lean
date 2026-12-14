import OMAStatements.S_mo_496999

-- Proof of OMA.S_mo_496999.main (|a n| <= 2^n for all n >= 1) via the theta duplication
-- identity, the Catalan functional equation S(w)^2 = T(w^4) * S(F(w)), nonnegativity of
-- coefficients of log S(w), and finite partial-sum induction on (0, 1).

open scoped BigOperators
open PowerSeries

namespace Z

-- ============================================================
-- Section 1: Elementary PowerSeries helpers over R
-- ============================================================

private lemma q0 {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) : p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal.mp hp

private lemma q1 {A : ℝ⟦X⟧} (h0 : constantCoeff A = 0) :
    ∀ d n : ℕ, n < d → PowerSeries.coeff n (A ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, n, h => by
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = n := q0 hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hp1 : p.1 < d := by omega
      rw [q1 h0 d p.1 hp1, zero_mul]

private lemma q2 {A : ℝ⟦X⟧}
    (h0 : constantCoeff A = 0) (h1 : PowerSeries.coeff 1 A = 0) :
    ∀ d n : ℕ, n < 2 * d → PowerSeries.coeff n (A ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, n, h => by
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = n := q0 hp
    by_cases hp2 : p.2 < 2
    · interval_cases p.2
      · rw [coeff_zero_eq_constantCoeff, h0, mul_zero]
      · rw [h1, mul_zero]
    · have hp1 : p.1 < 2 * d := by omega
      rw [q2 h0 h1 d p.1 hp1, zero_mul]

private lemma q3 {A : ℝ⟦X⟧} (h0 : constantCoeff A = 0)
    (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (subst A f) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (A ^ d) := by
  have hhs : HasSubst A := HasSubst.of_constantCoeff_zero' h0
  change (MvPowerSeries.coeff (Finsupp.single () n)) (subst A f) = _
  rw [PowerSeries.coeff_subst hhs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d _ => rfl
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hd
    have hz : PowerSeries.coeff n (A ^ d) = 0 := q1 h0 d n (by omega)
    change PowerSeries.coeff d f • PowerSeries.coeff n (A ^ d) = 0
    rw [hz, smul_zero]

private lemma q4 {A : ℝ⟦X⟧} (h0 : constantCoeff A = 0) (f : ℝ⟦X⟧) :
    constantCoeff (subst A f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, q3 h0]
  simp [coeff_zero_eq_constantCoeff]

private lemma q5 {f : ℝ⟦X⟧} (hd : derivative ℝ f = 0) :
    f = C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k =>
    have h := congr_arg (PowerSeries.coeff k) hd
    rw [coeff_derivative, map_zero] at h
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hz : PowerSeries.coeff (k + 1) f = 0 := (mul_eq_zero.mp h).resolve_right hne
    rw [hz, coeff_succ_C]

private lemma q6 (A : ℝ⟦X⟧) (h0 : constantCoeff A = 0) (n : ℕ) :
    PowerSeries.coeff n (subst A (exp ℝ)) =
      ∑ d ∈ Finset.range (n + 1), ((d.factorial : ℝ)⁻¹) * PowerSeries.coeff n (A ^ d) := by
  rw [q3 h0]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_exp]
  simp

private lemma q7 {A B : ℝ⟦X⟧}
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) :
    subst (A + B) (exp ℝ) = subst A (exp ℝ) * subst B (exp ℝ) := by
  have hAB : constantCoeff (A + B) = 0 := by simp [hA, hB]
  ext n
  rw [q6 (A + B) hAB n, coeff_mul]
  have hLHS :
      ∑ d ∈ Finset.range (n + 1), ((d.factorial : ℝ)⁻¹) * PowerSeries.coeff n ((A + B) ^ d) =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
        ((i.factorial : ℝ)⁻¹ * ((d - i).factorial : ℝ)⁻¹) *
          PowerSeries.coeff n (A ^ i * B ^ (d - i)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [add_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (d.choose i : ℝ) * (i.factorial : ℝ) * ((d - i).factorial : ℝ) =
        (d.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
    have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
    have hi_ne : (i.factorial : ℝ) ≠ 0 := by positivity
    have hdi_ne : ((d - i).factorial : ℝ) ≠ 0 := by positivity
    have hcoeff : PowerSeries.coeff n (A ^ i * B ^ (d - i) * ((d.choose i : ℕ) : ℝ⟦X⟧)) =
        (d.choose i : ℝ) * PowerSeries.coeff n (A ^ i * B ^ (d - i)) := by
      have hc : ((d.choose i : ℕ) : ℝ⟦X⟧) = C (d.choose i : ℝ) := by
        rw [map_natCast]
      rw [mul_comm, hc, coeff_C_mul]
    rw [hcoeff]
    have hrat : (d.factorial : ℝ)⁻¹ * (d.choose i : ℝ) =
        (i.factorial : ℝ)⁻¹ * ((d - i).factorial : ℝ)⁻¹ := by
      field_simp
      linarith
    calc
      (d.factorial : ℝ)⁻¹ * ((d.choose i : ℝ) * PowerSeries.coeff n (A ^ i * B ^ (d - i)))
          = ((d.factorial : ℝ)⁻¹ * (d.choose i : ℝ)) *
              PowerSeries.coeff n (A ^ i * B ^ (d - i)) := by ring
      _ = ((i.factorial : ℝ)⁻¹ * ((d - i).factorial : ℝ)⁻¹) *
              PowerSeries.coeff n (A ^ i * B ^ (d - i)) := by rw [hrat]
  rw [hLHS]
  have hRHS :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (subst A (exp ℝ)) * PowerSeries.coeff p.2 (subst B (exp ℝ)) =
      ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)),
        ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) *
          PowerSeries.coeff n (A ^ ij.1 * B ^ ij.2) := by
    have h1 :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (subst A (exp ℝ)) * PowerSeries.coeff p.2 (subst B (exp ℝ)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ)⁻¹ * PowerSeries.coeff p.1 (A ^ i)) *
          (∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ * PowerSeries.coeff p.2 (B ^ j)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum : p.1 + p.2 = n := q0 hp
      rw [q6 A hA p.1, q6 B hB p.2]
      congr 1
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        rw [Finset.mem_range] at hi
        rw [q1 hA i p.1 (by omega), mul_zero]
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        rw [Finset.mem_range] at hj
        rw [q1 hB j p.2 (by omega), mul_zero]
    rw [h1]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal n)]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hRHS]
  have htri :
      ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)),
        ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) *
          PowerSeries.coeff n (A ^ ij.1 * B ^ ij.2) =
      ∑ ij ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ij => ij.1 + ij.2 ≤ n)),
        ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) *
          PowerSeries.coeff n (A ^ ij.1 * B ^ ij.2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ij hij hnot
    rw [Finset.mem_filter] at hnot
    have hgt : n < ij.1 + ij.2 := by
      by_contra hle
      exact hnot ⟨hij, Nat.le_of_not_lt hle⟩
    have hz : PowerSeries.coeff n (A ^ ij.1 * B ^ ij.2) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = n := q0 hp
      by_cases hlt : p.1 < ij.1
      · rw [q1 hA ij.1 p.1 hlt, zero_mul]
      · have hlt2 : p.2 < ij.2 := by omega
        rw [q1 hB ij.2 p.2 hlt2, mul_zero]
    rw [hz, mul_zero]
  rw [htri]
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    omega
  · intro p1 _ p2 _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    ext <;> omega
  · intro s hs
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
    refine ⟨(s.2, s.1 - s.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · ext
      · dsimp only; omega
      · dsimp only; rfl
  · intro p _
    simp

private lemma q8 {A : ℝ⟦X⟧} (h0 : constantCoeff A = 0) :
    derivative ℝ (subst A (exp ℝ)) = derivative ℝ A * subst A (exp ℝ) := by
  ext n
  let P : ℝ⟦X⟧ := ∑ d ∈ Finset.range (n + 2), C ((d.factorial : ℝ)⁻¹) * (A ^ d)
  have hP_eq : ∀ k ≤ n + 1, PowerSeries.coeff k P = PowerSeries.coeff k (subst A (exp ℝ)) := by
    intro k hk
    rw [q6 A h0 k]
    simp only [P, map_sum, coeff_C_mul]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro d _ hd
    rw [Finset.mem_range] at hd
    rw [q1 h0 d k (by omega), mul_zero]
  have hderiv_lhs : PowerSeries.coeff n (derivative ℝ (subst A (exp ℝ))) =
      PowerSeries.coeff n (derivative ℝ P) := by
    rw [coeff_derivative, coeff_derivative, hP_eq (n + 1) le_rfl]
  rw [hderiv_lhs]
  have hderivP : derivative ℝ P =
      derivative ℝ A * ∑ d ∈ Finset.range (n + 1), C ((d.factorial : ℝ)⁻¹) * (A ^ d) := by
    simp only [P, map_sum]
    rw [Finset.sum_range_succ']
    have hz0 : derivative ℝ (C ((Nat.factorial 0 : ℝ)⁻¹) * A ^ 0) = 0 := by
      rw [pow_zero, mul_one, derivative_C]
    rw [hz0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      derivative_pow, Nat.add_sub_cancel]
    have hfac : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hc : (((d + 1 : ℕ) : ℝ⟦X⟧)) = C ((d : ℝ) + 1) := by
      rw [← map_natCast (C : ℝ →+* ℝ⟦X⟧)]; push_cast; rfl
    rw [hc]
    have h2 : C (((d + 1).factorial : ℝ)⁻¹) * (C ((d : ℝ) + 1) * A ^ d * derivative ℝ A) =
        C (((d + 1).factorial : ℝ)⁻¹ * ((d : ℝ) + 1)) * (derivative ℝ A * A ^ d) := by
      rw [map_mul]; ring
    rw [h2]
    have hrat : (((d + 1).factorial : ℝ)⁻¹ * ((d : ℝ) + 1)) = (d.factorial : ℝ)⁻¹ := by
      rw [hfac]; field_simp
    rw [hrat]; ring
  rw [hderivP, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := q0 hp
  congr 1
  rw [q6 A h0 p.2]
  simp only [map_sum, coeff_C_mul]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro d _ hd
  rw [Finset.mem_range] at hd
  rw [q1 h0 d p.2 (by omega), mul_zero]

-- ============================================================
-- Section 2: Theta series and Z^2 bijection identities
-- ============================================================

private lemma q9 {a b : ℤ} {m : ℕ} (h : a * a + b * b = (m : ℤ)) :
    -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ) := by
  have ha : a * a ≤ (m : ℤ) := by nlinarith [mul_self_nonneg b]
  constructor
  · nlinarith [mul_self_nonneg (a + 1)]
  · nlinarith [mul_self_nonneg (a - 1)]

private lemma q10 {a b : ℤ} {m : ℕ} (h : a * a + b * b = 2 * (m : ℤ)) :
    Even (a + b) := by
  rw [Int.even_iff]
  have h1 : (a * a) % 2 = a % 2 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;> rw [Int.mul_emod, ha] <;> norm_num
  have h2 : (b * b) % 2 = b % 2 := by
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> rw [Int.mul_emod, hb] <;> norm_num
  have h3 : (a * a + b * b) % 2 = 0 := by rw [h]; omega
  rw [Int.add_emod, h1, h2] at h3
  rw [Int.add_emod]
  exact h3

private lemma q11 (z : ℤ) : ((z.natAbs * z.natAbs : ℕ) : ℤ) = z * z := by
  rw [Nat.cast_mul]; exact Int.natAbs_mul_self' z

private noncomputable def q12 : ℝ⟦X⟧ :=
  mk fun k => if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℝ) else 0

private noncomputable def q13 : ℝ⟦X⟧ :=
  mk fun k => if k = 0 then (1 : ℝ)
    else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0

private noncomputable def q14 : ℝ⟦X⟧ := q13 + C 2 * q12
private noncomputable def q15 : ℝ⟦X⟧ := q13 - C 2 * q12

private lemma q16 (M n : ℕ) (hM : n ≤ M) :
    PowerSeries.coeff n q14 =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if k * k = (n : ℤ) then (1 : ℝ) else 0 := by
  have hval : PowerSeries.coeff n q14 =
      if n = 0 then 1 else if Nat.sqrt n ^ 2 = n then 2 else 0 := by
    simp only [q14, q13, q12, map_add, coeff_C_mul, coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte]
      by_cases hsq : Nat.sqrt n ^ 2 = n
      · simp only [hsq, ↓reduceIte, true_and]
        by_cases hodd : Odd (Nat.sqrt n)
        · have hnot4 : ¬ (4 ∣ n) := by
            obtain ⟨r, hr⟩ := hodd
            intro ⟨q, hq⟩
            have h1 : 4 * (r * r + r) + 1 = 4 * q := by
              calc 4 * (r * r + r) + 1 = (2 * r + 1) ^ 2 := by ring
                _ = Nat.sqrt n ^ 2 := by rw [hr]
                _ = n := hsq
                _ = 4 * q := hq
            omega
          simp [hodd, hnot4]
        · have heven : Even (Nat.sqrt n) := Nat.not_odd_iff_even.mp hodd
          obtain ⟨r, hr⟩ := heven
          have h4 : 4 ∣ n := ⟨r * r, by rw [← hsq, hr]; ring⟩
          have hdiv : n / 4 = r * r := by
            have : n = 4 * (r * r) := by rw [← hsq, hr]; ring
            omega
          have hsq4 : Nat.sqrt (n / 4) ^ 2 = n / 4 := by
            rw [hdiv, Nat.sqrt_eq]; ring
          simp [hodd, h4, hsq4]
      · simp only [hsq, ↓reduceIte, false_and, mul_zero, add_zero]
        have hnot : ¬ (4 ∣ n ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
          rintro ⟨⟨q, hq⟩, hsq4⟩
          have hqeq : n / 4 = q := by omega
          rw [hqeq] at hsq4
          have hnsq : (2 * Nat.sqrt q) ^ 2 = n := by
            calc (2 * Nat.sqrt q) ^ 2 = 4 * (Nat.sqrt q ^ 2) := by ring
              _ = 4 * q := by rw [hsq4]
              _ = n := hq.symm
          have hsqrt : Nat.sqrt n = 2 * Nat.sqrt q := by
            rw [← hnsq, sq, Nat.sqrt_eq]
          rw [hsqrt] at hsq
          exact hsq hnsq
        simp [hnot]
  rw [hval]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, Nat.cast_zero]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro k _ hk; simp [mul_eq_zero, hk]
    · intro h0; exfalso; apply h0; simp
  · simp only [hn0, ↓reduceIte]
    by_cases hsq : Nat.sqrt n ^ 2 = n
    · simp only [hsq, ↓reduceIte]
      set m : ℕ := Nat.sqrt n
      have hm_pos : 0 < m := by
        by_contra h
        have : m = 0 := by omega
        rw [this] at hsq; simp at hsq; exact hn0 hsq.symm
      have hm_le : m ≤ M := by
        have : m ≤ m * m := Nat.le_mul_self m
        have : m * m = n := by rw [← sq]; exact hsq
        omega
      have hpair : (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => k * k = (n : ℤ)) =
          {(m : ℤ), -(m : ℤ)} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hk⟩
          have hmn : (m : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast (by rw [← sq]; exact hsq)
          have hdiff : (k - m) * (k + m) = 0 := by linarith
          rcases mul_eq_zero.mp hdiff with h1 | h2
          · left; linarith
          · right; linarith
        · rintro (rfl | rfl)
          · refine ⟨⟨by omega, by omega⟩, by exact_mod_cast (by rw [← sq]; exact hsq)⟩
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hmn : (m : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast (by rw [← sq]; exact hsq)
            linarith
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : (m : ℤ) ≠ -(m : ℤ))]
      norm_num
    · simp only [hsq, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hk
      · exfalso
        have hnat : k.natAbs ^ 2 = n := by
          have : (k.natAbs : ℤ) ^ 2 = (n : ℤ) := by rw [sq, Int.natAbs_mul_self']; exact hk
          exact_mod_cast this
        have hsqrt : Nat.sqrt n = k.natAbs := by rw [← hnat, sq, Nat.sqrt_eq]
        rw [hsqrt] at hsq
        exact hsq hnat
      · rfl

private lemma q17 (M n : ℕ) (hM : n ≤ M) :
    PowerSeries.coeff n q15 =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if k * k = (n : ℤ) then (-1 : ℝ) ^ k.natAbs else 0 := by
  have hval : PowerSeries.coeff n q15 =
      if n = 0 then 1 else if Nat.sqrt n ^ 2 = n then 2 * (-1 : ℝ) ^ (Nat.sqrt n) else 0 := by
    simp only [q15, q13, q12, map_sub, coeff_C_mul, coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte]
      by_cases hsq : Nat.sqrt n ^ 2 = n
      · simp only [hsq, ↓reduceIte, true_and]
        by_cases hodd : Odd (Nat.sqrt n)
        · have hnot4 : ¬ (4 ∣ n) := by
            obtain ⟨r, hr⟩ := hodd
            intro ⟨q, hq⟩
            have h1 : 4 * (r * r + r) + 1 = 4 * q := by
              calc 4 * (r * r + r) + 1 = (2 * r + 1) ^ 2 := by ring
                _ = Nat.sqrt n ^ 2 := by rw [hr]
                _ = n := hsq
                _ = 4 * q := hq
            omega
          simp [hodd, hnot4, Odd.neg_one_pow hodd]
        · have heven : Even (Nat.sqrt n) := Nat.not_odd_iff_even.mp hodd
          obtain ⟨r, hr⟩ := heven
          have h4 : 4 ∣ n := ⟨r * r, by rw [← hsq, hr]; ring⟩
          have hdiv : n / 4 = r * r := by
            have : n = 4 * (r * r) := by rw [← hsq, hr]; ring
            omega
          have hsq4 : Nat.sqrt (n / 4) ^ 2 = n / 4 := by
            rw [hdiv, Nat.sqrt_eq]; ring
          have hev_pow : (-1 : ℝ) ^ (Nat.sqrt n) = 1 := Even.neg_one_pow ⟨r, hr⟩
          simp [hodd, h4, hsq4, hev_pow]
      · simp only [hsq, ↓reduceIte, false_and, mul_zero, sub_zero]
        have hnot : ¬ (4 ∣ n ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
          rintro ⟨⟨q, hq⟩, hsq4⟩
          have hqeq : n / 4 = q := by omega
          rw [hqeq] at hsq4
          have hnsq : (2 * Nat.sqrt q) ^ 2 = n := by
            calc (2 * Nat.sqrt q) ^ 2 = 4 * (Nat.sqrt q ^ 2) := by ring
              _ = 4 * q := by rw [hsq4]
              _ = n := hq.symm
          have hsqrt : Nat.sqrt n = 2 * Nat.sqrt q := by
            rw [← hnsq, sq, Nat.sqrt_eq]
          rw [hsqrt] at hsq
          exact hsq hnsq
        simp [hnot]
  rw [hval]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, Nat.cast_zero]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro k _ hk; simp [mul_eq_zero, hk]
    · intro h0; exfalso; apply h0; simp
  · simp only [hn0, ↓reduceIte]
    by_cases hsq : Nat.sqrt n ^ 2 = n
    · simp only [hsq, ↓reduceIte]
      set m : ℕ := Nat.sqrt n
      have hm_pos : 0 < m := by
        by_contra h
        have : m = 0 := by omega
        rw [this] at hsq; simp at hsq; exact hn0 hsq.symm
      have hm_le : m ≤ M := by
        have : m ≤ m * m := Nat.le_mul_self m
        have : m * m = n := by rw [← sq]; exact hsq
        omega
      have hpair : (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => k * k = (n : ℤ)) =
          {(m : ℤ), -(m : ℤ)} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hk⟩
          have hmn : (m : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast (by rw [← sq]; exact hsq)
          have hdiff : (k - m) * (k + m) = 0 := by linarith
          rcases mul_eq_zero.mp hdiff with h1 | h2
          · left; linarith
          · right; linarith
        · rintro (rfl | rfl)
          · refine ⟨⟨by omega, by omega⟩, by exact_mod_cast (by rw [← sq]; exact hsq)⟩
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hmn : (m : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast (by rw [← sq]; exact hsq)
            linarith
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : (m : ℤ) ≠ -(m : ℤ))]
      simp only [Int.natAbs_natCast, Int.natAbs_neg]
      ring
    · simp only [hsq, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hk
      · exfalso
        have hnat : k.natAbs ^ 2 = n := by
          have : (k.natAbs : ℤ) ^ 2 = (n : ℤ) := by rw [sq, Int.natAbs_mul_self']; exact hk
          exact_mod_cast this
        have hsqrt : Nat.sqrt n = k.natAbs := by rw [← hnat, sq, Nat.sqrt_eq]
        rw [hsqrt] at hsq
        exact hsq hnat
      · rfl

private lemma q18 (w1 w2 : ℤ → ℝ) (f1 f2 : ℝ⟦X⟧)
    (hf1 : ∀ M n, n ≤ M → PowerSeries.coeff n f1 =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if k * k = (n : ℤ) then w1 k else 0)
    (hf2 : ∀ M n, n ≤ M → PowerSeries.coeff n f2 =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if k * k = (n : ℤ) then w2 k else 0)
    (M n : ℕ) (hM : n ≤ M) :
    PowerSeries.coeff n (f1 * f2) =
      ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)),
        if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then w1 p.1 * w2 p.2 else 0 := by
  rw [coeff_mul]
  have hstep :
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff ab.1 f1 * PowerSeries.coeff ab.2 f2 =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)),
          if p.1 * p.1 = (ab.1 : ℤ) ∧ p.2 * p.2 = (ab.2 : ℤ) then w1 p.1 * w2 p.2 else 0 := by
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = n := q0 hab
    rw [hf1 M ab.1 (by omega), hf2 M ab.2 (by omega)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp_all
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hsum : p.1 * p.1 + p.2 * p.2 = (n : ℤ)
  · simp only [hsum, ↓reduceIte]
    have h1 := q11 p.1
    have h2 := q11 p.2
    have hnat : p.1.natAbs * p.1.natAbs + p.2.natAbs * p.2.natAbs = n := by
      have : ((p.1.natAbs * p.1.natAbs + p.2.natAbs * p.2.natAbs : ℕ) : ℤ) = (n : ℤ) := by
        rw [Nat.cast_add, h1, h2]; exact hsum
      exact_mod_cast this
    rw [Finset.sum_eq_single (p.1.natAbs * p.1.natAbs, p.2.natAbs * p.2.natAbs)]
    · simp [h1, h2]
    · intro ab _ hne
      split_ifs with hcond
      · exfalso
        apply hne
        ext
        · have : ((p.1.natAbs * p.1.natAbs : ℕ) : ℤ) = (ab.1 : ℤ) := by rw [h1, hcond.1]
          exact_mod_cast this.symm
        · have : ((p.2.natAbs * p.2.natAbs : ℕ) : ℤ) = (ab.2 : ℤ) := by rw [h2, hcond.2]
          exact_mod_cast this.symm
      · rfl
    · intro hnot
      exfalso; apply hnot
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hnat
  · simp only [hsum, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro ab hab
    have hsum' : ab.1 + ab.2 = n := q0 hab
    split_ifs with hcond
    · exfalso; apply hsum
      have : ((ab.1 + ab.2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hsum'
      push_cast at this
      linarith [hcond.1, hcond.2]
    · rfl

private lemma q19 (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (subst (X ^ 2 : ℝ⟦X⟧) f) =
      if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  have h0 : constantCoeff (X ^ 2 : ℝ⟦X⟧) = 0 := by simp
  rw [q3 h0]
  have hpow : ∀ d : ℕ, ((X ^ 2 : ℝ⟦X⟧) ^ d) = X ^ (2 * d) := fun d => by rw [← pow_mul]
  simp_rw [hpow, coeff_X_pow]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    obtain ⟨m, hm⟩ := hev
    have hdiv : n / 2 = m := by omega
    rw [hdiv, Finset.sum_eq_single m]
    · simp [hm, two_mul]
    · intro d _ hne
      have : n ≠ 2 * d := by omega
      simp [this]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]; omega
  · simp only [hev, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro d _
    have : n ≠ 2 * d := fun h => hev ⟨d, by omega⟩
    simp [this]

private lemma q20 :
    q14 ^ 2 + q15 ^ 2 = C 2 * (subst (X ^ 2 : ℝ⟦X⟧) q14) ^ 2 := by
  have hhs : HasSubst (X ^ 2 : ℝ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [← subst_pow hhs]
  ext n
  rw [map_add, coeff_C_mul, q19]
  rw [sq, sq, q18 (fun _ => 1) (fun _ => 1) q14 q14
    q16 q16 n n le_rfl]
  rw [q18 (fun k => (-1 : ℝ) ^ k.natAbs) (fun k => (-1 : ℝ) ^ k.natAbs) q15 q15
    q17 q17 n n le_rfl]
  rw [← Finset.sum_add_distrib]
  have hcomb :
      ∑ p ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)),
        ((if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then (1 : ℝ) * 1 else 0) +
         (if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then (-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ p.2.natAbs else 0)) =
      ∑ p ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun p => p.1 * p.1 + p.2 * p.2 = (n : ℤ) ∧ Even (p.1 + p.2))), (2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hsq : p.1 * p.1 + p.2 * p.2 = (n : ℤ)
    · simp only [hsq, ↓reduceIte, mul_one, true_and]
      have hpar : Even (p.1 + p.2) ↔ Even (p.1.natAbs + p.2.natAbs) := by
        rw [Int.even_iff, Nat.even_iff]
        omega
      rw [← pow_add]
      by_cases hev : Even (p.1 + p.2)
      · have hev' : Even (p.1.natAbs + p.2.natAbs) := hpar.mp hev
        simp [hev, Even.neg_one_pow hev']; norm_num
      · have hodd' : Odd (p.1.natAbs + p.2.natAbs) :=
          Nat.not_even_iff_odd.mp (fun h => hev (hpar.mpr h))
        simp [hev, Odd.neg_one_pow hodd']
    · simp [hsq]
  rw [hcomb]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    obtain ⟨m, hm⟩ := hn
    have hdiv : n / 2 = m := by omega
    rw [hdiv, q18 (fun _ => 1) (fun _ => 1) q14 q14
      q16 q16 n m (by omega)]
    rw [Finset.mul_sum]
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      obtain ⟨_, hsq, ⟨r, hr⟩⟩ := hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hu : (p.1 + p.2) / 2 = r := by omega
      have hv : (p.1 - p.2) / 2 = p.1 - r := by omega
      have h2m : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : n = 2 * m)
      have huv : r * r + (p.1 - r) * (p.1 - r) = (m : ℤ) := by
        have h2 : p.2 = 2 * r - p.1 := by omega
        rw [h2, h2m] at hsq
        linarith
      have hrb := q9 huv
      have hvb := q9 (by linarith : (p.1 - r) * (p.1 - r) + r * r = (m : ℤ))
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hu, hv]; exact huv
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter] at hp1 hp2
      obtain ⟨_, _, ⟨r1, hr1⟩⟩ := hp1
      obtain ⟨_, _, ⟨r2, hr2⟩⟩ := hp2
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
      obtain ⟨_, hqsq⟩ := hq
      have h2m : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : n = 2 * m)
      have hpsq : (q.1 + q.2) * (q.1 + q.2) + (q.1 - q.2) * (q.1 - q.2) = (n : ℤ) := by
        rw [h2m]; linarith
      have hb1 := q9 hpsq
      have hb2 := q9
        (by linarith : (q.1 - q.2) * (q.1 - q.2) + (q.1 + q.2) * (q.1 + q.2) = (n : ℤ))
      refine ⟨(q.1 + q.2, q.1 - q.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hb1, hb2⟩, hpsq, ⟨q.1, by ring⟩⟩
      · ext <;> omega
    · intro _ _; rfl
  · simp only [hn, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hsq, ⟨r, hr⟩⟩ := hp
    exfalso
    apply hn
    have h2 : p.1 * p.1 + p.2 * p.2 = 2 * (r * r + (p.1 - r) * (p.1 - r)) := by
      have hp2 : p.2 = 2 * r - p.1 := by omega
      rw [hp2]; ring
    rw [hsq] at h2
    have hkn : 0 ≤ r * r + (p.1 - r) * (p.1 - r) := by nlinarith
    exact ⟨(r * r + (p.1 - r) * (p.1 - r)).toNat, by omega⟩

private lemma q21 :
    q14 * q15 = (subst (X ^ 2 : ℝ⟦X⟧) q15) ^ 2 := by
  have hhs : HasSubst (X ^ 2 : ℝ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [← subst_pow hhs]
  ext n
  rw [q19]
  rw [q18 (fun _ => 1) (fun k => (-1 : ℝ) ^ k.natAbs) q14 q15
    q16 q17 n n le_rfl]
  simp_rw [one_mul]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    obtain ⟨m, hm⟩ := hn
    have hdiv : n / 2 = m := by omega
    rw [hdiv, sq, q18 (fun k => (-1 : ℝ) ^ k.natAbs) (fun k => (-1 : ℝ) ^ k.natAbs)
      q15 q15 q17 q17 n m (by omega)]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      obtain ⟨_, hsq⟩ := hp
      have h2m : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : n = 2 * m)
      have hev : Even (p.1 + p.2) := q10 (h2m ▸ hsq)
      obtain ⟨r, hr⟩ := hev
      have hu : (p.1 + p.2) / 2 = r := by omega
      have hv : (p.1 - p.2) / 2 = p.1 - r := by omega
      have huv : r * r + (p.1 - r) * (p.1 - r) = (m : ℤ) := by
        have h2 : p.2 = 2 * r - p.1 := by omega
        rw [h2, h2m] at hsq
        linarith
      have hrb := q9 huv
      have hvb := q9 (by linarith : (p.1 - r) * (p.1 - r) + r * r = (m : ℤ))
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hu, hv]; exact huv
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter] at hp1 hp2
      have h2m : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : n = 2 * m)
      obtain ⟨r1, hr1⟩ := q10 (h2m ▸ hp1.2)
      obtain ⟨r2, hr2⟩ := q10 (h2m ▸ hp2.2)
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
      obtain ⟨_, hqsq⟩ := hq
      have h2m : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : n = 2 * m)
      have hpsq : (q.1 + q.2) * (q.1 + q.2) + (q.1 - q.2) * (q.1 - q.2) = (n : ℤ) := by
        rw [h2m]; linarith
      have hb1 := q9 hpsq
      have hb2 := q9
        (by linarith : (q.1 - q.2) * (q.1 - q.2) + (q.1 + q.2) * (q.1 + q.2) = (n : ℤ))
      refine ⟨(q.1 + q.2, q.1 - q.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hb1, hb2⟩, hpsq⟩
      · ext <;> omega
    · intro p hp
      rw [Finset.mem_filter] at hp
      have h2m : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : n = 2 * m)
      obtain ⟨r, hr⟩ := q10 (h2m ▸ hp.2)
      rw [← pow_add]
      have hpar : p.2.natAbs % 2 = (((p.1 + p.2) / 2).natAbs + ((p.1 - p.2) / 2).natAbs) % 2 := by
        omega
      rcases Nat.mod_two_eq_zero_or_one p.2.natAbs with h0 | h1
      · have h0' : (((p.1 + p.2) / 2).natAbs + ((p.1 - p.2) / 2).natAbs) % 2 = 0 := by omega
        rw [Even.neg_one_pow (Nat.even_iff.mpr h0), Even.neg_one_pow (Nat.even_iff.mpr h0')]
      · have h1' : (((p.1 + p.2) / 2).natAbs + ((p.1 - p.2) / 2).natAbs) % 2 = 1 := by omega
        rw [Odd.neg_one_pow (Nat.odd_iff.mpr h1), Odd.neg_one_pow (Nat.odd_iff.mpr h1')]
  · simp only [hn, ↓reduceIte]
    set S := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
    have hswap :
        ∑ p ∈ S, (if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then (-1 : ℝ) ^ p.2.natAbs else 0) =
        ∑ p ∈ S, (if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then -((-1 : ℝ) ^ p.2.natAbs) else 0) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_product] at hp ⊢
        exact ⟨hp.2, hp.1⟩
      · intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        ext <;> [exact h.2; exact h.1]
      · intro q hq
        simp only [S, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), Finset.mem_product.mpr ⟨hq.2, hq.1⟩, rfl⟩
      · intro p _
        by_cases hsq : p.1 * p.1 + p.2 * p.2 = (n : ℤ)
        · have hsq' : p.2 * p.2 + p.1 * p.1 = (n : ℤ) := by linarith
          simp only [hsq, hsq', ↓reduceIte]
          have hodd_n : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
          have hpar : (p.1.natAbs + p.2.natAbs) % 2 = 1 := by
            have h1 := q11 p.1
            have h2 := q11 p.2
            have hnat : p.1.natAbs * p.1.natAbs + p.2.natAbs * p.2.natAbs = n := by
              have : ((p.1.natAbs * p.1.natAbs + p.2.natAbs * p.2.natAbs : ℕ) : ℤ) = (n : ℤ) := by
                rw [Nat.cast_add, h1, h2]; exact hsq
              exact_mod_cast this
            have hm1 : (p.1.natAbs * p.1.natAbs) % 2 = p.1.natAbs % 2 := by
              rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one p.1.natAbs with h | h <;> simp [h]
            have hm2 : (p.2.natAbs * p.2.natAbs) % 2 = p.2.natAbs % 2 := by
              rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one p.2.natAbs with h | h <;> simp [h]
            omega
          rcases Nat.mod_two_eq_zero_or_one p.1.natAbs with ha | ha
          · have hb : p.2.natAbs % 2 = 1 := by omega
            rw [Even.neg_one_pow (Nat.even_iff.mpr ha), Odd.neg_one_pow (Nat.odd_iff.mpr hb)]
          · have hb : p.2.natAbs % 2 = 0 := by omega
            rw [Odd.neg_one_pow (Nat.odd_iff.mpr ha), Even.neg_one_pow (Nat.even_iff.mpr hb)]
            norm_num
        · have hsq' : ¬ (p.2 * p.2 + p.1 * p.1 = (n : ℤ)) := fun h => hsq (by linarith)
          simp [hsq, hsq']
    have hneg :
        ∑ p ∈ S, (if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then -((-1 : ℝ) ^ p.2.natAbs) else 0) =
        -(∑ p ∈ S, (if p.1 * p.1 + p.2 * p.2 = (n : ℤ) then (-1 : ℝ) ^ p.2.natAbs else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    linarith

-- ============================================================
-- Section 3: Explicit Catalan, Binomial, and Log series
-- ============================================================

private noncomputable def q22 : ℝ⟦X⟧ :=
  mk fun n => if 4 ∣ n then (catalan (n / 4) : ℝ) / (4 : ℝ) ^ (n / 4) else 0

private noncomputable def q23 : ℝ⟦X⟧ :=
  1 - C (1 / 2) * X ^ 4 * q22

private noncomputable def q24 : ℝ⟦X⟧ :=
  C (1 / 2) * X ^ 2 * q22

private noncomputable def q25 : ℝ⟦X⟧ :=
  mk fun n => if 4 ∣ n then ((Nat.choose (2 * (n / 4)) (n / 4) : ℕ) : ℝ) / (4 : ℝ) ^ (n / 4) else 0

private noncomputable def q26 : ℝ⟦X⟧ :=
  mk fun n => if 0 < n ∧ 4 ∣ n then
    ((Nat.choose (2 * (n / 4)) (n / 4) : ℕ) : ℝ) / ((2 * ((n / 4 : ℕ) : ℝ)) * (4 : ℝ) ^ (n / 4))
    else 0

private lemma q27 (n : ℕ) : 0 ≤ PowerSeries.coeff n q22 := by
  simp only [q22, coeff_mk]
  split_ifs <;> positivity

private lemma q28 (n : ℕ) : 0 ≤ PowerSeries.coeff n q24 := by
  have h : q24 = C (1 / 2) * (X ^ 2 * q22) := by simp [q24, mul_assoc]
  rw [h, coeff_C_mul]
  by_cases hn : 2 ≤ n
  · rw [show n = (n - 2) + 2 by omega, coeff_X_pow_mul']
    have := q27 (n - 2)
    positivity
  · have hlt : n < 2 := by omega
    rw [coeff_mul]
    have hz : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (X ^ 2 : ℝ⟦X⟧) * PowerSeries.coeff p.2 q22 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = n := q0 hp
      rw [coeff_X_pow, if_neg (by omega), zero_mul]
    rw [hz, mul_zero]

private lemma q29 (n : ℕ) : 0 ≤ PowerSeries.coeff n q26 := by
  simp only [q26, coeff_mk]
  split_ifs <;> positivity

private lemma q30 : constantCoeff q22 = 1 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [q22]

private lemma q31 : constantCoeff q23 = 1 := by
  simp [q23, q30]

private lemma q32 : constantCoeff q24 = 0 := by
  simp [q24]

private lemma q33 : PowerSeries.coeff 1 q24 = 0 := by
  rw [show q24 = C (1 / 2) * (X ^ 2 * q22) by simp [q24, mul_assoc], coeff_C_mul, coeff_mul]
  have hz : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1,
      PowerSeries.coeff p.1 (X ^ 2 : ℝ⟦X⟧) * PowerSeries.coeff p.2 q22 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = 1 := q0 hp
    rw [coeff_X_pow, if_neg (by omega), zero_mul]
  rw [hz, mul_zero]

private lemma q34 : constantCoeff q25 = 1 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [q25]

private lemma q35 : constantCoeff q26 = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [q26]

private lemma q36 : X ^ 4 * q22 ^ 2 = C 4 * q22 - C 4 := by
  ext n
  rw [map_sub, coeff_C_mul]
  by_cases hn4 : n < 4
  · have hL : PowerSeries.coeff n (X ^ 4 * q22 ^ 2) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = n := q0 hp
      rw [coeff_X_pow, if_neg (by omega), zero_mul]
    rw [hL]
    interval_cases n <;> simp [q22]
  · have hge : 4 ≤ n := by omega
    have hL : PowerSeries.coeff n (X ^ 4 * q22 ^ 2) = PowerSeries.coeff (n - 4) (q22 ^ 2) := by
      rw [coeff_X_pow_mul', if_pos hge]
    have hC4 : PowerSeries.coeff n (C (4 : ℝ)) = 0 := by
      have : n ≠ 0 := by omega
      rw [coeff_C, if_neg this]
    rw [hL, hC4, sub_zero, sq, coeff_mul]
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, hk⟩ := h4
      have hk_pos : 1 ≤ k := by omega
      set m : ℕ := k - 1
      have hn_eq : n = 4 * (m + 1) := by omega
      have hsub : n - 4 = 4 * m := by omega
      rw [hsub]
      have hR : 4 * PowerSeries.coeff n q22 = (catalan (m + 1) : ℝ) / (4 : ℝ) ^ m := by
        simp only [q22, coeff_mk, show 4 ∣ n from ⟨m + 1, hn_eq⟩, ↓reduceIte,
          show n / 4 = m + 1 by omega, pow_succ]
        field_simp
      rw [hR, catalan_succ', Nat.cast_sum, Finset.sum_div]
      -- Filter antidiagonal (4*m) to multiples of 4 and match with antidiagonal m
      have hfilt :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (4 * m),
            PowerSeries.coeff p.1 q22 * PowerSeries.coeff p.2 q22 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (4 * m)).filter (fun p => 4 ∣ p.1 ∧ 4 ∣ p.2),
            PowerSeries.coeff p.1 q22 * PowerSeries.coeff p.2 q22 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hnot
        rw [Finset.mem_filter] at hnot
        by_cases h1 : 4 ∣ p.1
        · have h2 : ¬ (4 ∣ p.2) := fun h2 => hnot ⟨hp, h1, h2⟩
          simp [q22, h2]
        · simp [q22, h1]
      rw [hfilt]
      refine Finset.sum_bij (fun p _ => (p.1 / 4, p.2 / 4)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hsum : p.1 + p.2 = 4 * m := q0 hp.1
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        have hsum : q.1 + q.2 = m := q0 hq
        refine ⟨(4 * q.1, 4 * q.2), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩
        · ext <;> omega
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hsum : p.1 + p.2 = 4 * m := q0 hp.1
        obtain ⟨h1, h2⟩ := hp.2
        simp only [q22, coeff_mk, h1, h2, ↓reduceIte, Nat.cast_mul]
        rw [div_mul_div_comm, ← pow_add, show p.1 / 4 + p.2 / 4 = m by omega]
    · have hR : 4 * PowerSeries.coeff n q22 = 0 := by simp [q22, h4]
      rw [hR]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = n - 4 := q0 hp
      by_cases h1 : 4 ∣ p.1
      · have h2 : ¬ (4 ∣ p.2) := by
          intro h2; apply h4
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          exact ⟨a + b + 1, by omega⟩
        simp [q22, h2]
      · simp [q22, h1]

private lemma q37 : q23 ^ 2 = 1 - X ^ 4 := by
  have hT := q36
  have h1 : q23 = 1 - C (1 / 2) * X ^ 4 * q22 := rfl
  have hC : C (1 / 2 : ℝ) * C (1 / 2 : ℝ) * C (4 : ℝ) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num
  have hC2 : C (1 / 2 : ℝ) * C (4 : ℝ) = C (2 : ℝ) := by rw [← map_mul]; norm_num
  calc
    q23 ^ 2 = 1 - C 2 * C (1 / 2) * X ^ 4 * q22 + (C (1 / 2) * C (1 / 2)) * X ^ 4 * (X ^ 4 * q22 ^ 2) := by
      have hc2 : (2 : ℝ⟦X⟧) = C 2 := by rw [← map_ofNat C 2]
      rw [h1, ← hc2]; ring
    _ = 1 - X ^ 4 * q22 + (C (1 / 2) * C (1 / 2)) * X ^ 4 * (C 4 * q22 - C 4) := by
      rw [hT, show C (2 : ℝ) * C (1 / 2 : ℝ) = 1 by rw [← map_mul]; norm_num, one_mul]
    _ = 1 - X ^ 4 * q22 + (C (1 / 2) * C (1 / 2) * C 4) * X ^ 4 * q22 -
          (C (1 / 2) * C (1 / 2) * C 4) * X ^ 4 := by ring
    _ = 1 - X ^ 4 := by rw [hC]; ring

private lemma q38 : q22 * (1 + q23) = C 2 := by
  have hT := q36
  have h1 : 1 + q23 = C 2 - C (1 / 2) * X ^ 4 * q22 := by
    rw [q23]; have : (1 : ℝ⟦X⟧) + 1 = C 2 := by rw [← map_one C, ← map_add]; norm_num
    linear_combination this
  calc
    q22 * (1 + q23) = C 2 * q22 - C (1 / 2) * (X ^ 4 * q22 ^ 2) := by rw [h1]; ring
    _ = C 2 * q22 - C (1 / 2) * (C 4 * q22 - C 4) := by rw [hT]
    _ = C 2 * q22 - (C (1 / 2) * C 4) * q22 + (C (1 / 2) * C 4) := by ring
    _ = C 2 := by
      rw [show C (1 / 2 : ℝ) * C (4 : ℝ) = C (2 : ℝ) by rw [← map_mul]; norm_num]
      ring

private lemma q39 : q24 * (1 + q23) = X ^ 2 := by
  calc
    q24 * (1 + q23) = C (1 / 2) * X ^ 2 * (q22 * (1 + q23)) := by rw [q24]; ring
    _ = C (1 / 2) * X ^ 2 * C 2 := by rw [q38]
    _ = (C (1 / 2) * C 2) * X ^ 2 := by ring
    _ = X ^ 2 := by
      rw [show C (1 / 2 : ℝ) * C (2 : ℝ) = 1 by rw [← map_mul]; norm_num, one_mul]

private lemma q40 (m : ℕ) :
    (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = (4 * m + 2) * Nat.choose (2 * m) m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have hsub2 : 2 * m - m = m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfacm : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hpos : 0 < m.factorial * m.factorial * (m + 1) := by positivity
  have hmul : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (m.factorial * m.factorial * (m + 1)) =
      (4 * m + 2) * Nat.choose (2 * m) m * (m.factorial * m.factorial * (m + 1)) := by
    have hL : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (m.factorial * m.factorial * (m + 1)) =
        Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial := by
      rw [hfacm]; ring
    have hR : (4 * m + 2) * Nat.choose (2 * m) m * (m.factorial * m.factorial * (m + 1)) =
        (2 * m + 2) * (2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by
      ring
    rw [hL, hR, h1, h2, hfac2]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma q41 : (1 - X ^ 4) * derivative ℝ q25 = C 2 * X ^ 3 * q25 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_derivative]
  have hR : PowerSeries.coeff n (C 2 * X ^ 3 * q25) =
      if 3 ≤ n then 2 * PowerSeries.coeff (n - 3) q25 else 0 := by
    rw [mul_assoc, coeff_C_mul]
    by_cases h3 : 3 ≤ n
    · simp only [h3, ↓reduceIte]
      rw [coeff_X_pow_mul', if_pos h3]
    · simp only [h3, ↓reduceIte, coeff_mul]
      have hz : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (X ^ 3 : ℝ⟦X⟧) * PowerSeries.coeff p.2 q25 = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hsum : p.1 + p.2 = n := q0 hp
        rw [coeff_X_pow, if_neg (by omega), zero_mul]
      rw [hz, mul_zero]
  have hX4 : PowerSeries.coeff n (X ^ 4 * derivative ℝ q25) =
      if 4 ≤ n then PowerSeries.coeff (n - 3) q25 * ((n - 4 : ℕ) + 1 : ℝ) else 0 := by
    by_cases h4 : 4 ≤ n
    · simp only [h4, ↓reduceIte]
      rw [coeff_X_pow_mul', if_pos h4, coeff_derivative, show n - 4 + 1 = n - 3 by omega]
    · simp only [h4, ↓reduceIte, coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum : p.1 + p.2 = n := q0 hp
      rw [coeff_X_pow, if_neg (by omega), zero_mul]
  rw [hR, hX4]
  by_cases hmod : n % 4 = 3
  · set m : ℕ := n / 4
    have hn : n = 4 * m + 3 := by omega
    have h3 : 3 ≤ n := by omega
    have h4div1 : 4 ∣ (n + 1) := ⟨m + 1, by omega⟩
    have h4div0 : 4 ∣ (n - 3) := ⟨m, by omega⟩
    have hd1 : (n + 1) / 4 = m + 1 := by omega
    have hd0 : (n - 3) / 4 = m := by omega
    simp only [h3, ↓reduceIte]
    have hstep : ((m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) =
        ((4 * m + 2 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
      exact_mod_cast q40 m
    by_cases hm0 : m = 0
    · have hn3 : n = 3 := by omega
      subst hn3
      simp [q25]; norm_num
    · have h4ge : 4 ≤ n := by omega
      simp only [h4ge, ↓reduceIte, q25, coeff_mk, h4div1, h4div0, hd1, hd0]
      have hn_cast : ((n : ℝ) + 1) = 4 * ((m : ℝ) + 1) := by
        have : n + 1 = 4 * (m + 1) := by omega
        exact_mod_cast this
      have hn4_cast : (((n - 4 : ℕ) : ℝ) + 1) = 4 * (m : ℝ) := by
        have : n - 4 + 1 = 4 * m := by omega
        exact_mod_cast this
      rw [hn_cast, hn4_cast, pow_succ]
      have hpow_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
      have hstep' : (((m : ℝ) + 1) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ)) =
          (4 * (m : ℝ) + 2) * ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
        push_cast at hstep ⊢; linarith
      field_simp
      linarith
  · have hnot1 : ¬ (4 ∣ (n + 1)) := by omega
    have hnot0 : 3 ≤ n → ¬ (4 ∣ (n - 3)) := by omega
    have hB1 : PowerSeries.coeff (n + 1) q25 = 0 := by simp [q25, hnot1]
    rw [hB1, zero_mul, zero_sub]
    by_cases h3 : 3 ≤ n
    · have hB0 : PowerSeries.coeff (n - 3) q25 = 0 := by simp [q25, hnot0 h3]
      simp [h3, hB0]
    · have h4 : ¬ (4 ≤ n) := by omega
      simp [h3, h4]

private lemma q42 : (1 - X ^ 4) * q25 ^ 2 = 1 := by
  have hd : derivative ℝ ((1 - X ^ 4) * q25 ^ 2) = 0 := by
    have hd1 : derivative ℝ (1 - X ^ 4 : ℝ⟦X⟧) = -(C 4 * X ^ 3) := by
      rw [map_sub, derivative_one, derivative_pow, derivative_X]
      have h4 : (4 : ℝ⟦X⟧) = C 4 := by rw [← map_ofNat C 4]
      simp [h4]
    have hd2 : derivative ℝ (q25 ^ 2) = C 2 * q25 * derivative ℝ q25 := by
      rw [derivative_pow]
      have h2 : (2 : ℝ⟦X⟧) = C 2 := by rw [← map_ofNat C 2]
      simp [h2]
    rw [Derivation.leibniz, hd1, hd2, smul_eq_mul, smul_eq_mul]
    have hB := q41
    calc
      (1 - X ^ 4) * (C 2 * q25 * derivative ℝ q25) + q25 ^ 2 * -(C 4 * X ^ 3)
          = C 2 * q25 * ((1 - X ^ 4) * derivative ℝ q25) - C 4 * X ^ 3 * q25 ^ 2 := by ring
      _ = C 2 * q25 * (C 2 * X ^ 3 * q25) - C 4 * X ^ 3 * q25 ^ 2 := by rw [hB]
      _ = (C 2 * C 2 - C 4) * X ^ 3 * q25 ^ 2 := by ring
      _ = 0 := by
        rw [show C (2 : ℝ) * C (2 : ℝ) - C (4 : ℝ) = 0 by rw [← map_mul, ← map_sub]; norm_num]
        simp
  have heq := q5 hd
  have hc : constantCoeff ((1 - X ^ 4) * q25 ^ 2) = 1 := by
    simp [q34]
  rw [hc, map_one] at heq
  exact heq

private lemma q43 : q23 * q25 = 1 := by
  have hsq : (q23 * q25) ^ 2 = 1 := by
    calc (q23 * q25) ^ 2 = q23 ^ 2 * q25 ^ 2 := by ring
      _ = (1 - X ^ 4) * q25 ^ 2 := by rw [q37]
      _ = 1 := q42
  have hfac : (q23 * q25 - 1) * (q23 * q25 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hc := congr_arg constantCoeff h2
    simp [q31, q34] at hc

private lemma q44 : X * derivative ℝ q26 = C 2 * (q25 - 1) := by
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, q34]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_C_mul, map_sub]
    have h1 : PowerSeries.coeff (k + 1) (1 : ℝ⟦X⟧) = 0 := by simp [coeff_one]
    rw [h1, sub_zero]
    simp only [q26, q25, coeff_mk]
    by_cases h4 : 4 ∣ (k + 1)
    · have hpos : 0 < k + 1 := Nat.succ_pos k
      simp only [hpos, h4, and_self, ↓reduceIte]
      set m : ℕ := (k + 1) / 4
      have hm_pos : 0 < m := by
        obtain ⟨r, hr⟩ := h4; omega
      have hcast : ((k : ℝ) + 1) = 4 * (m : ℝ) := by
        obtain ⟨r, hr⟩ := h4
        have : k + 1 = 4 * m := by omega
        exact_mod_cast this
      rw [hcast]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hp_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      ring
    · simp [h4]

private lemma q45 : derivative ℝ q22 = derivative ℝ q26 * q22 := by
  have hdT : q23 * derivative ℝ q22 = X ^ 3 * q22 ^ 2 := by
    have h := congr_arg (derivative ℝ) q36
    have hdX4 : derivative ℝ (X ^ 4 : ℝ⟦X⟧) = C 4 * X ^ 3 := by
      rw [derivative_pow, derivative_X]
      have h4 : (4 : ℝ⟦X⟧) = C 4 := by rw [← map_ofNat C 4]
      simp [h4]
    have hdT2 : derivative ℝ (q22 ^ 2) = C 2 * q22 * derivative ℝ q22 := by
      rw [derivative_pow]
      have h2 : (2 : ℝ⟦X⟧) = C 2 := by rw [← map_ofNat C 2]
      simp [h2]
    rw [Derivation.leibniz, hdX4, hdT2, map_sub, Derivation.leibniz, derivative_C,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    have h' : X ^ 4 * (C 2 * q22 * derivative ℝ q22) + q22 ^ 2 * (C 4 * X ^ 3) =
        C 4 * derivative ℝ q22 := by
      simpa using h
    have hU : C 2 * q23 = C 2 - X ^ 4 * q22 := by
      rw [q23]
      have hc : C (2 : ℝ) * C (1 / 2 : ℝ) = 1 := by rw [← map_mul]; norm_num
      linear_combination -hc * X ^ 4 * q22
    have hC4 : C (4 : ℝ) = C (2 : ℝ) * C (2 : ℝ) := by rw [← map_mul]; norm_num
    have hEq2 : C 4 * (q23 * derivative ℝ q22 - X ^ 3 * q22 ^ 2) = 0 := by
      rw [hC4] at h' ⊢
      linear_combination C 2 * hU * derivative ℝ q22 - h'
    have hC4_ne : (C (4 : ℝ) : ℝ⟦X⟧) ≠ 0 := by
      intro hz; have := congr_arg constantCoeff hz; simp at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEq2).resolve_left hC4_ne)
  have hXUT : X * q23 * (derivative ℝ q26 * q22) = X * q23 * derivative ℝ q22 := by
    calc
      X * q23 * (derivative ℝ q26 * q22)
          = (X * derivative ℝ q26) * q23 * q22 := by ring
      _ = C 2 * (q25 - 1) * q23 * q22 := by rw [q44]
      _ = C 2 * (q23 * q25 - q23) * q22 := by ring
      _ = C 2 * (1 - q23) * q22 := by rw [q43]
      _ = C 2 * (C (1 / 2) * X ^ 4 * q22) * q22 := by rw [q23]; ring
      _ = (C 2 * C (1 / 2)) * X ^ 4 * q22 ^ 2 := by ring
      _ = X ^ 4 * q22 ^ 2 := by
        rw [show C (2 : ℝ) * C (1 / 2 : ℝ) = 1 by rw [← map_mul]; norm_num, one_mul]
      _ = X * (X ^ 3 * q22 ^ 2) := by ring
      _ = X * (q23 * derivative ℝ q22) := by rw [← hdT]
      _ = X * q23 * derivative ℝ q22 := by ring
  have hXU_ne : (X * q23 : ℝ⟦X⟧) ≠ 0 := by
    intro hz
    have h1 := congr_arg (PowerSeries.coeff 1) hz
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, q31, map_zero] at h1
    norm_num at h1
  exact (mul_left_cancel₀ hXU_ne hXUT).symm

private lemma q46 : subst q26 (exp ℝ) = q22 := by
  have h0 : constantCoeff q26 = 0 := q35
  have h0n : constantCoeff (-q26) = 0 := by simp [h0]
  have hd : derivative ℝ (q22 * subst (-q26) (exp ℝ)) = 0 := by
    rw [Derivation.leibniz, q8 h0n, map_neg, q45]
    simp only [smul_eq_mul]; ring
  have heq := q5 hd
  have hc : constantCoeff (q22 * subst (-q26) (exp ℝ)) = 1 := by
    rw [map_mul, q30, q4 h0n, constantCoeff_exp, mul_one]
  rw [hc, map_one] at heq
  have hmul : subst (-q26) (exp ℝ) * subst q26 (exp ℝ) = 1 := by
    rw [← q7 h0n h0, neg_add_cancel]
    ext n
    rw [q6 0 (by simp) n, coeff_one]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro d _
      cases d with
      | zero => simp [coeff_one]
      | succ j => rw [zero_pow (Nat.succ_ne_zero j), map_zero, mul_zero]
  calc
    subst q26 (exp ℝ) = 1 * subst q26 (exp ℝ) := (one_mul _).symm
    _ = (q22 * subst (-q26) (exp ℝ)) * subst q26 (exp ℝ) := by rw [← heq]
    _ = q22 * (subst (-q26) (exp ℝ) * subst q26 (exp ℝ)) := by ring
    _ = q22 := by rw [hmul, mul_one]

-- ============================================================
-- Section 4: Functional equation R^2 = subst F R and log S >= 0
-- ============================================================

private lemma q47 {G Y1 Y2 : ℝ⟦X⟧}
    (hG : constantCoeff G = 0) (hY1 : constantCoeff Y1 = 0) (hY2 : constantCoeff Y2 = 0)
    (heq1 : C 2 * subst Y1 q12 = G * subst Y1 q13)
    (heq2 : C 2 * subst Y2 q12 = G * subst Y2 q13) :
    Y1 = Y2 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, hY1, hY2]
    | succ m =>
      have hpow_eq : ∀ d : ℕ, 2 ≤ d →
          PowerSeries.coeff (m + 1) (Y1 ^ d) = PowerSeries.coeff (m + 1) (Y2 ^ d) := by
        intro d hd
        -- By induction on d >= 2 using Y1.coeff k = Y2.coeff k for k <= m
        have hlt_eq : ∀ k ≤ m, PowerSeries.coeff k Y1 = PowerSeries.coeff k Y2 :=
          fun k hk => ih k (by omega)
        have hpow_le : ∀ j k, k ≤ m → PowerSeries.coeff k (Y1 ^ j) = PowerSeries.coeff k (Y2 ^ j) := by
          intro j
          induction j with
          | zero => intro k _; rfl
          | succ j ihj =>
            intro k hk
            rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hsum : p.1 + p.2 = k := q0 hp
            rw [ihj p.1 (by omega), hlt_eq p.2 (by omega)]
        rw [show d = (d - 1) + 1 by omega, pow_succ, pow_succ, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m + 1 := q0 hp
        by_cases hp2 : p.2 = 0
        · simp [hp2, coeff_zero_eq_constantCoeff, hY1, hY2]
        · by_cases hp1 : p.1 = 0
          · have hd1 : 1 ≤ d - 1 := by omega
            rw [hp1, q1 hY1 (d - 1) 0 (by omega),
              q1 hY2 (d - 1) 0 (by omega), zero_mul, zero_mul]
          · rw [hpow_le (d - 1) p.1 (by omega), hlt_eq p.2 (by omega)]
      have hD_eq : ∀ k ≤ m,
          PowerSeries.coeff k (subst Y1 q13) = PowerSeries.coeff k (subst Y2 q13) := by
        intro k hk
        rw [q3 hY1, q3 hY2]
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1
        have hpow_le : ∀ j r, r ≤ m → PowerSeries.coeff r (Y1 ^ j) = PowerSeries.coeff r (Y2 ^ j) := by
          intro j
          induction j with
          | zero => intro r _; rfl
          | succ j ihj =>
            intro r hr
            rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hsum : p.1 + p.2 = r := q0 hp
            rw [ihj p.1 (by omega), ih p.2 (by omega)]
        exact hpow_le d k hk
      have hRHS_eq :
          PowerSeries.coeff (m + 1) (G * subst Y1 q13) =
          PowerSeries.coeff (m + 1) (G * subst Y2 q13) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m + 1 := q0 hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, coeff_zero_eq_constantCoeff, hG, zero_mul, zero_mul]
        · rw [hD_eq p.2 (by omega)]
      have hLHS_eq :
          PowerSeries.coeff (m + 1) (C 2 * subst Y1 q12) =
          PowerSeries.coeff (m + 1) (C 2 * subst Y2 q12) := by
        rw [heq1, heq2, hRHS_eq]
      rw [coeff_C_mul, coeff_C_mul, q3 hY1, q3 hY2] at hLHS_eq
      have hN0 : PowerSeries.coeff 0 q12 = 0 := by simp [q12]
      have hN1 : PowerSeries.coeff 1 q12 = 1 := by simp [q12]
      have hsplit : ∀ Y : ℝ⟦X⟧,
          ∑ d ∈ Finset.range (m + 2), PowerSeries.coeff d q12 * PowerSeries.coeff (m + 1) (Y ^ d) =
          PowerSeries.coeff (m + 1) Y +
          ∑ d ∈ Finset.Ico 2 (m + 2), PowerSeries.coeff d q12 * PowerSeries.coeff (m + 1) (Y ^ d) := by
        intro Y
        rw [Finset.sum_range_succ', hN0, zero_mul, add_zero]
        rw [Finset.sum_range_succ', hN1, pow_one, one_mul, add_comm]
        congr 1
        refine Finset.sum_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
        · intro i1 _ i2 _ h; omega
        · intro d hd; rw [Finset.mem_Ico] at hd; exact ⟨d - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      rw [hsplit Y1, hsplit Y2] at hLHS_eq
      have htail :
          ∑ d ∈ Finset.Ico 2 (m + 2), PowerSeries.coeff d q12 * PowerSeries.coeff (m + 1) (Y1 ^ d) =
          ∑ d ∈ Finset.Ico 2 (m + 2), PowerSeries.coeff d q12 * PowerSeries.coeff (m + 1) (Y2 ^ d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Ico] at hd
        rw [hpow_eq d hd.1]
      rw [htail] at hLHS_eq
      linarith

private noncomputable def q48 : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    (1 / 2) * (PowerSeries.coeff (n + 1) q26 +
      ∑ k : Fin (n + 1), q48 k.1 * PowerSeries.coeff (n + 1) (q24 ^ k.1))

private lemma q49 : ∀ n : ℕ, 0 ≤ q48 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [q48]
    | succ m =>
      rw [q48]
      have hLT := q29 (m + 1)
      have hFpow : ∀ k n, 0 ≤ PowerSeries.coeff n (q24 ^ k) := by
        intro k
        induction k with
        | zero => intro j; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
        | succ k ihk =>
          intro j
          rw [pow_succ, coeff_mul]
          exact Finset.sum_nonneg fun p _ => mul_nonneg (ihk p.1) (q28 p.2)
      have hsum : 0 ≤ ∑ k : Fin (m + 1), q48 k.1 * PowerSeries.coeff (m + 1) (q24 ^ k.1) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (ih k.1 k.2) (hFpow k.1 (m + 1))
      linarith

private noncomputable def q50 : ℝ⟦X⟧ := mk q48

private lemma q51 : constantCoeff q50 = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [q50, q48]

private lemma q52 : C 2 * q50 = q26 + subst q24 q50 := by
  ext n
  rw [coeff_C_mul, map_add, q3 q32]
  cases n with
  | zero => simp [q50, q48, q26]
  | succ m =>
    simp only [q50, coeff_mk]
    rw [q48]
    have hsum :
        ∑ d ∈ Finset.range (m + 2), q48 d * PowerSeries.coeff (m + 1) (q24 ^ d) =
        ∑ k : Fin (m + 1), q48 k.1 * PowerSeries.coeff (m + 1) (q24 ^ k.1) := by
      rw [Finset.sum_range_succ,
        q2 q32 q33 (m + 1) (m + 1) (by omega),
        mul_zero, add_zero,
        Fin.sum_univ_eq_sum_range (fun k => q48 k * PowerSeries.coeff (m + 1) (q24 ^ k))]
    rw [hsum]
    ring

private lemma q53 {S1 S2 : ℝ⟦X⟧}
    (h1 : constantCoeff S1 = 1) (h2 : constantCoeff S2 = 1)
    (heq1 : S1 ^ 2 = q22 * subst q24 S1)
    (heq2 : S2 ^ 2 = q22 * subst q24 S2) :
    S1 = S2 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, h1, h2]
    | succ m =>
      have hsub_eq : ∀ k ≤ m + 1,
          PowerSeries.coeff k (subst q24 S1) = PowerSeries.coeff k (subst q24 S2) := by
        intro k hk
        rw [q3 q32, q3 q32]
        refine Finset.sum_congr rfl fun d hd => ?_
        by_cases hdm : d ≤ m
        · rw [ih d (by omega)]
        · have hlt : k < 2 * d := by omega
          rw [q2 q32 q33 d k hlt,
            mul_zero, mul_zero]
      have hRHS_eq :
          PowerSeries.coeff (m + 1) (q22 * subst q24 S1) =
          PowerSeries.coeff (m + 1) (q22 * subst q24 S2) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m + 1 := q0 hp
        rw [hsub_eq p.2 (by omega)]
      have hLHS_eq : PowerSeries.coeff (m + 1) (S1 ^ 2) = PowerSeries.coeff (m + 1) (S2 ^ 2) := by
        rw [heq1, heq2, hRHS_eq]
      rw [sq, sq, coeff_mul, coeff_mul] at hLHS_eq
      have hsplit : ∀ Y : ℝ⟦X⟧, constantCoeff Y = 1 →
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
            PowerSeries.coeff p.1 Y * PowerSeries.coeff p.2 Y =
          2 * PowerSeries.coeff (m + 1) Y +
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
            PowerSeries.coeff p.1 Y * PowerSeries.coeff p.2 Y := by
        intro Y hY
        have hdisj : Disjoint ({(0, m + 1), (m + 1, 0)} : Finset (ℕ × ℕ))
            ((Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_filter] at hp2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
          rcases hp1 with rfl | rfl <;> simp at hp2
        have hunion : ({(0, m + 1), (m + 1, 0)} : Finset (ℕ × ℕ)) ∪
            ((Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)) =
            Finset.HasAntidiagonal.antidiagonal (m + 1) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · rintro ((rfl | rfl) | ⟨hp, _⟩)
            · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
            · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
            · exact hp
          · intro hp
            have hsum : p.1 + p.2 = m + 1 := q0 hp
            by_cases h0 : p.1 = 0
            · left; left; ext <;> omega
            · by_cases h0' : p.2 = 0
              · left; right; ext <;> omega
              · right; exact ⟨hp, h0, h0'⟩
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj, Finset.sum_pair (by intro h; simp at h)]
        simp [coeff_zero_eq_constantCoeff, hY]
        ring
      rw [hsplit S1 h1, hsplit S2 h2] at hLHS_eq
      have hmid :
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
            PowerSeries.coeff p.1 S1 * PowerSeries.coeff p.2 S1 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
            PowerSeries.coeff p.1 S2 * PowerSeries.coeff p.2 S2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have hsum : p.1 + p.2 = m + 1 := q0 hp.1
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      rw [hmid] at hLHS_eq
      linarith

-- ============================================================
-- Section 5: Real partial-sum bounds on (0, 1)
-- ============================================================

private lemma q54 {A : ℝ⟦X⟧} (hA : ∀ n, 0 ≤ PowerSeries.coeff n A) :
    ∀ k n : ℕ, 0 ≤ PowerSeries.coeff n (A ^ k)
  | 0, n => by rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | k + 1, n => by
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (q54 hA k p.1) (hA p.2)

private lemma q55 {A B : ℝ⟦X⟧}
    (hA : ∀ n, 0 ≤ PowerSeries.coeff n A) (hB : ∀ n, 0 ≤ PowerSeries.coeff n B)
    {w : ℝ} (hw : 0 ≤ w) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n (A * B) * w ^ n ≤
      (∑ i ∈ Finset.range (M + 1), PowerSeries.coeff i A * w ^ i) *
      (∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j B * w ^ j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hL :
      ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n (A * B) * w ^ n =
      ∑ ij ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (PowerSeries.coeff ij.1 A * w ^ ij.1) * (PowerSeries.coeff ij.2 B * w ^ ij.2) := by
    simp_rw [coeff_mul, Finset.sum_mul]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun ij _ => (⟨ij.1 + ij.2, ij⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      rw [Finset.mem_sigma, Finset.mem_range]
      dsimp only
      exact ⟨by omega, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
    · intro p1 _ p2 _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact heq.2
    · intro s hs
      rw [Finset.mem_sigma, Finset.mem_range] at hs
      have hsum : s.2.1 + s.2.2 = s.1 := q0 hs.2
      refine ⟨s.2, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      · ext
        · dsimp only; exact hsum
        · dsimp only; rfl
    · intro ij _
      dsimp only
      rw [pow_add]; ring
  rw [hL]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro ij _ _
  exact mul_nonneg (mul_nonneg (hA ij.1) (pow_nonneg hw ij.1))
    (mul_nonneg (hB ij.2) (pow_nonneg hw ij.2))

private lemma q56 {A : ℝ⟦X⟧} (hA : ∀ n, 0 ≤ PowerSeries.coeff n A)
    {w : ℝ} (hw : 0 ≤ w) (M : ℕ) :
    ∀ k : ℕ, ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n (A ^ k) * w ^ n ≤
      (∑ i ∈ Finset.range (M + 1), PowerSeries.coeff i A * w ^ i) ^ k
  | 0 => by
    rw [pow_zero, pow_zero, Finset.sum_eq_single 0]
    · simp [coeff_one]
    · intro n _ hn; simp [coeff_one, hn]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos M))
  | k + 1 => by
    rw [pow_succ, pow_succ]
    calc
      ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n (A ^ k * A) * w ^ n
          ≤ (∑ i ∈ Finset.range (M + 1), PowerSeries.coeff i (A ^ k) * w ^ i) *
            (∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j A * w ^ j) :=
            q55 (q54 hA k) hA hw M
      _ ≤ (∑ i ∈ Finset.range (M + 1), PowerSeries.coeff i A * w ^ i) ^ k *
            (∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j A * w ^ j) := by
            apply mul_le_mul_of_nonneg_right (q56 hA hw M k)
            exact Finset.sum_nonneg fun j _ => mul_nonneg (hA j) (pow_nonneg hw j)

private noncomputable def q57 (w : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 - w ^ 4))
private noncomputable def q58 (w : ℝ) : ℝ := w ^ 2 / (1 + Real.sqrt (1 - w ^ 4))

private lemma q59 (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    1 + (1 / 4) * w ^ 4 * (q57 w) ^ 2 = q57 w := by
  have hw4 : w ^ 4 < 1 := pow_lt_one₀ (le_of_lt hw0) hw1 (by norm_num)
  have h1w : 0 < 1 - w ^ 4 := by linarith
  have hsq : (Real.sqrt (1 - w ^ 4)) ^ 2 = 1 - w ^ 4 := Real.sq_sqrt (le_of_lt h1w)
  have hden : 0 < 1 + Real.sqrt (1 - w ^ 4) := by positivity
  simp only [q57]
  field_simp
  nlinarith [hsq]

private lemma q60 {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    0 < q58 w ∧ q58 w < 1 := by
  have hw4 : w ^ 4 < 1 := pow_lt_one₀ (le_of_lt hw0) hw1 (by norm_num)
  have hsq_pos : 0 < Real.sqrt (1 - w ^ 4) := Real.sqrt_pos.mpr (by linarith)
  have hden : 1 < 1 + Real.sqrt (1 - w ^ 4) := by linarith
  simp only [q58]
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    have : w ^ 2 < 1 := by nlinarith
    linarith

private lemma q61 (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    ∀ M : ℕ, ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q22 * w ^ n ≤ q57 w := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    have hw4 : w ^ 4 < 1 := pow_lt_one₀ (le_of_lt hw0) hw1 (by norm_num)
    have hsq_le : Real.sqrt (1 - w ^ 4) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [pow_nonneg (le_of_lt hw0) 4]
    have hTge1 : 1 ≤ q57 w := by
      simp only [q57]
      rw [le_div_iff₀ (by positivity)]
      linarith
    by_cases hM4 : M < 4
    · have hsum : ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q22 * w ^ n = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [q22]
        · intro n hn hn0
          rw [Finset.mem_range] at hn
          have hnot : ¬ (4 ∣ n) := by omega
          simp [q22, hnot]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos M))
      rw [hsum]; exact hTge1
    · have hrec : q22 = 1 + C (1 / 4) * (X ^ 4 * q22 ^ 2) := by
        have hT := q36
        have h1 : C (1 / 4 : ℝ) * C (4 : ℝ) = 1 := by rw [← map_mul]; norm_num
        symm
        calc
          1 + C (1 / 4) * (X ^ 4 * q22 ^ 2) = 1 + C (1 / 4) * (C 4 * q22 - C 4) := by rw [hT]
          _ = 1 + (C (1 / 4) * C 4) * q22 - (C (1 / 4) * C 4) := by ring
          _ = q22 := by rw [h1]; ring
      have hsplit :
          ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q22 * w ^ n =
          1 + (1 / 4) * w ^ 4 *
            ∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k (q22 ^ 2) * w ^ k := by
        conv_lhs => rw [hrec]
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n (1 : ℝ⟦X⟧) * w ^ n = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp [coeff_one]
          · intro n _ hn0; simp [coeff_one, hn0]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos M))
        rw [h1]
        congr 1
        simp_rw [coeff_C_mul]
        rw [Finset.mul_sum]
        have hfilt :
            ∑ n ∈ Finset.range (M + 1), 1 / 4 * PowerSeries.coeff n (X ^ 4 * q22 ^ 2) * w ^ n =
            ∑ n ∈ (Finset.range (M + 1)).filter (fun n => 4 ≤ n),
              1 / 4 * PowerSeries.coeff n (X ^ 4 * q22 ^ 2) * w ^ n := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro n _ hnot
          rw [Finset.mem_filter] at hnot
          have hlt : n < 4 := by
            by_contra hge; exact hnot ⟨‹_›, Nat.le_of_not_lt hge⟩
          have hz : PowerSeries.coeff n (X ^ 4 * q22 ^ 2) = 0 := by
            rw [coeff_mul]
            apply Finset.sum_eq_zero
            intro p hp
            have hsum : p.1 + p.2 = n := q0 hp
            rw [coeff_X_pow, if_neg (by omega), zero_mul]
          rw [hz, mul_zero, zero_mul]
        rw [hfilt]
        refine Finset.sum_bij (fun n _ => n - 4) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_range]; omega
        · intro n1 hn1 n2 hn2 h
          rw [Finset.mem_filter] at hn1 hn2; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨k + 4, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]; omega
        · intro n hn
          rw [Finset.mem_filter] at hn
          rw [coeff_X_pow_mul', if_pos hn.2]
          have hpow : w ^ n = w ^ 4 * w ^ (n - 4) := by
            rw [← pow_add, show 4 + (n - 4) = n by omega]
          rw [hpow]; ring
      rw [hsplit]
      have hsq_le :
          ∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k (q22 ^ 2) * w ^ k ≤
          (∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k q22 * w ^ k) ^ 2 := by
        exact q56 q27 (le_of_lt hw0) (M - 4) 2
      have hih : ∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k q22 * w ^ k ≤ q57 w :=
        ih (M - 4) (by omega)
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k q22 * w ^ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (q27 k) (pow_nonneg (le_of_lt hw0) k)
      have hsq_le2 :
          (∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k q22 * w ^ k) ^ 2 ≤ (q57 w) ^ 2 :=
        pow_le_pow_left₀ hnonneg hih 2
      calc
        1 + 1 / 4 * w ^ 4 * ∑ k ∈ Finset.range (M - 4 + 1), PowerSeries.coeff k (q22 ^ 2) * w ^ k
            ≤ 1 + 1 / 4 * w ^ 4 * (q57 w) ^ 2 := by
              have hle := le_trans hsq_le hsq_le2
              have hw4_nn : 0 ≤ 1 / 4 * w ^ 4 := by positivity
              nlinarith
        _ = q57 w := q59 w hw0 hw1

private lemma q62 (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q24 * w ^ n ≤ q58 w := by
  by_cases hM2 : M < 2
  · have hz : ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q24 * w ^ n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_range] at hn
      have hlt : n < 2 := by omega
      interval_cases n
      · rw [coeff_zero_eq_constantCoeff, q32, zero_mul]
      · rw [q33, zero_mul]
    rw [hz]
    exact le_of_lt (q60 hw0 hw1).1
  · have hfilt :
        ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q24 * w ^ n =
        (1 / 2) * w ^ 2 *
          ∑ k ∈ Finset.range (M - 2 + 1), PowerSeries.coeff k q22 * w ^ k := by
      have hsub :
          ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q24 * w ^ n =
          ∑ n ∈ (Finset.range (M + 1)).filter (fun n => 2 ≤ n), PowerSeries.coeff n q24 * w ^ n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n _ hnot
        rw [Finset.mem_filter] at hnot
        have hlt : n < 2 := by by_contra hge; exact hnot ⟨‹_›, Nat.le_of_not_lt hge⟩
        interval_cases n
        · rw [coeff_zero_eq_constantCoeff, q32, zero_mul]
        · rw [q33, zero_mul]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_range]; omega
      · intro n1 hn1 n2 hn2 h
        rw [Finset.mem_filter] at hn1 hn2; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨k + 2, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro n hn
        rw [Finset.mem_filter] at hn
        have hF : q24 = C (1 / 2) * (X ^ 2 * q22) := by rw [q24, mul_assoc]
        rw [hF, coeff_C_mul, coeff_X_pow_mul', if_pos hn.2]
        have hpow : w ^ n = w ^ 2 * w ^ (n - 2) := by
          rw [← pow_add, show 2 + (n - 2) = n by omega]
        rw [hpow]; ring
    rw [hfilt]
    have hT := q61 w hw0 hw1 (M - 2)
    have hFeq : q58 w = (1 / 2) * w ^ 2 * q57 w := by
      simp only [q58, q57]; ring
    rw [hFeq]
    exact mul_le_mul_of_nonneg_left hT (by positivity)

private lemma q63 (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑ m ∈ Finset.range (M + 1),
      ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * t ^ m ≤ (Real.sqrt (1 - t))⁻¹ := by
  let Bpoly : ℝ → ℝ := fun x =>
    ∑ m ∈ Finset.range (M + 1), ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ m
  let hfun : ℝ → ℝ := fun x => 1 - Real.sqrt (1 - x) * Bpoly x
  have hBderiv : ∀ x : ℝ, HasDerivAt Bpoly
      (∑ m ∈ Finset.range M,
        ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
          (((m : ℝ) + 1) * x ^ m)) x := by
    intro x
    have h1 : HasDerivAt Bpoly
        (∑ m ∈ Finset.range (M + 1),
          ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * ((m : ℝ) * x ^ (m - 1))) x := by
      apply HasDerivAt.fun_sum
      intro m _
      exact (hasDerivAt_pow m x).const_mul _
    convert h1 using 1
    rw [Finset.sum_range_succ']
    simp
  have hpoly_id : ∀ x : ℝ,
      (1 - x) * (∑ m ∈ Finset.range M,
        ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
          (((m : ℝ) + 1) * x ^ m)) - (1 / 2) * Bpoly x =
      -((M : ℝ) + 1 / 2) * (((Nat.choose (2 * M) M : ℕ) : ℝ) / (4 : ℝ) ^ M) * x ^ M := by
    intro x
    have hterm : ∀ m : ℕ,
        ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) * (((m : ℝ) + 1) * x ^ m) =
        (((m : ℝ) + 1 / 2) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)) * x ^ m := by
      intro m
      have hcb : ((m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) =
          ((4 * m + 2 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
        exact_mod_cast q40 m
      push_cast at hcb
      have hc : ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) =
          ((m : ℝ) + 1 / 2) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m) := by
        rw [pow_succ]
        have hp : (4 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        linarith
      calc
        ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) * (((m : ℝ) + 1) * x ^ m)
            = (((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) * ((m : ℝ) + 1)) * x ^ m := by ring
        _ = (((m : ℝ) + 1 / 2) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)) * x ^ m := by rw [hc]
    simp_rw [hterm]
    -- Telescope (1 - x) * sum_{m < M} (m + 1/2) b_m x^m - (1/2) sum_{m <= M} b_m x^m
    let b : ℕ → ℝ := fun m => ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m
    have hb_rec : ∀ m : ℕ, ((m : ℝ) + 1) * b (m + 1) = ((m : ℝ) + 1 / 2) * b m := by
      intro m
      simp only [b]
      have hcb : ((m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) =
          ((4 * m + 2 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
        exact_mod_cast q40 m
      push_cast at hcb
      rw [pow_succ]
      have hp : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      nlinarith [hcb]
    change (1 - x) * (∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 2) * b m) * x ^ m) -
        (1 / 2) * (∑ m ∈ Finset.range (M + 1), b m * x ^ m) =
      -((M : ℝ) + 1 / 2) * b M * x ^ M
    have htele :
        (1 - x) * (∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 2) * b m) * x ^ m) =
        ∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 2) * b m * x ^ m -
          ((m : ℝ) + 1) * b (m + 1) * x ^ (m + 1)) := by
      rw [sub_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hb_rec m, pow_succ]; ring
    rw [htele]
    -- Reindex the second sum
    have hsplit :
        ∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 2) * b m * x ^ m -
          ((m : ℝ) + 1) * b (m + 1) * x ^ (m + 1)) =
        (1 / 2) * (∑ m ∈ Finset.range M, b m * x ^ m) - (M : ℝ) * b M * x ^ M := by
      rw [Finset.sum_sub_distrib]
      have hA :
          ∑ m ∈ Finset.range M, ((m : ℝ) + 1 / 2) * b m * x ^ m =
          ∑ m ∈ Finset.range M, (m : ℝ) * b m * x ^ m +
          (1 / 2) * ∑ m ∈ Finset.range M, b m * x ^ m := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hB :
          ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * b (m + 1) * x ^ (m + 1) =
          ∑ m ∈ Finset.range M, (m : ℝ) * b m * x ^ m + (M : ℝ) * b M * x ^ M := by
        have hsum1 := Finset.sum_range_succ (fun m => (m : ℝ) * b m * x ^ m) M
        have hsum2 := Finset.sum_range_succ' (fun m => (m : ℝ) * b m * x ^ m) M
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at hsum2
        linarith
      linarith
    rw [hsplit, Finset.sum_range_succ]
    ring
  have hderiv_h : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt hfun
        ((((M : ℝ) + 1 / 2) * (((Nat.choose (2 * M) M : ℕ) : ℝ) / (4 : ℝ) ^ M) * x ^ M) /
          Real.sqrt (1 - x)) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
    have hsq_ne : Real.sqrt (1 - x) ≠ 0 := ne_of_gt hsq_pos
    have hsq_deriv : HasDerivAt (fun y => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have := hsub.sqrt (ne_of_gt h1x)
      convert this using 1; ring
    have hprod := hsq_deriv.mul (hBderiv x)
    have hres : HasDerivAt hfun
        (-(-(1 / (2 * Real.sqrt (1 - x))) * Bpoly x +
          Real.sqrt (1 - x) * ∑ m ∈ Finset.range M,
            ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
              (((m : ℝ) + 1) * x ^ m))) x := hprod.const_sub 1
    have hdeq :
        -(-(1 / (2 * Real.sqrt (1 - x))) * Bpoly x +
          Real.sqrt (1 - x) * ∑ m ∈ Finset.range M,
            ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
              (((m : ℝ) + 1) * x ^ m)) =
        (((M : ℝ) + 1 / 2) * (((Nat.choose (2 * M) M : ℕ) : ℝ) / (4 : ℝ) ^ M) * x ^ M) /
          Real.sqrt (1 - x) := by
      have hpid := hpoly_id x
      have hsq2 : Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1 - x := Real.mul_self_sqrt (le_of_lt h1x)
      have h2s : 2 * Real.sqrt (1 - x) ≠ 0 := by positivity
      rw [eq_div_iff hsq_ne]
      have hmul :
          (-(-(1 / (2 * Real.sqrt (1 - x))) * Bpoly x +
            Real.sqrt (1 - x) * ∑ m ∈ Finset.range M,
              ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
                (((m : ℝ) + 1) * x ^ m))) * Real.sqrt (1 - x) =
          (1 / 2) * Bpoly x -
            (1 - x) * ∑ m ∈ Finset.range M,
              ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
                (((m : ℝ) + 1) * x ^ m) := by
        have hinv : 1 / (2 * Real.sqrt (1 - x)) * Real.sqrt (1 - x) = 1 / 2 := by
          field_simp
        calc
          (-(-(1 / (2 * Real.sqrt (1 - x))) * Bpoly x +
              Real.sqrt (1 - x) * ∑ m ∈ Finset.range M,
                ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
                  (((m : ℝ) + 1) * x ^ m))) * Real.sqrt (1 - x)
              = (1 / (2 * Real.sqrt (1 - x)) * Real.sqrt (1 - x)) * Bpoly x -
                (Real.sqrt (1 - x) * Real.sqrt (1 - x)) * ∑ m ∈ Finset.range M,
                  ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
                    (((m : ℝ) + 1) * x ^ m) := by ring
          _ = (1 / 2) * Bpoly x -
              (1 - x) * ∑ m ∈ Finset.range M,
                ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) *
                  (((m : ℝ) + 1) * x ^ m) := by rw [hinv, hsq2]
      rw [hmul]
      linarith [hpid]
    rw [hdeq] at hres
    exact hres
  have hmono : MonotoneOn hfun (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro x hx
      exact (hderiv_h x ⟨hx.1, lt_of_le_of_lt hx.2 ht1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv_h x ⟨le_of_lt hx.1, lt_trans hx.2 ht1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv_h x ⟨le_of_lt hx.1, lt_trans hx.2 ht1⟩).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2]
      positivity
  have h0_le : hfun 0 ≤ hfun t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hh0 : hfun 0 = 0 := by
    simp only [hfun, Bpoly, sub_zero, Real.sqrt_one, one_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; rw [zero_pow hm, mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos M))
  rw [hh0] at h0_le
  have h1t : 0 < 1 - t := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
  have hprod_le : Real.sqrt (1 - t) * Bpoly t ≤ 1 := by linarith [h0_le]
  calc
    Bpoly t = (Real.sqrt (1 - t))⁻¹ * (Real.sqrt (1 - t) * Bpoly t) := by field_simp
    _ ≤ (Real.sqrt (1 - t))⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (Real.sqrt (1 - t))⁻¹ := mul_one _

private lemma q64 (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑ m ∈ Finset.Icc 1 M,
      ((Nat.choose (2 * m) m : ℕ) : ℝ) / ((2 * (m : ℝ)) * (4 : ℝ) ^ m) * t ^ m ≤
      Real.log (2 / (1 + Real.sqrt (1 - t))) := by
  let Lpoly : ℝ → ℝ := fun x =>
    ∑ m ∈ Finset.Icc 1 M,
      ((Nat.choose (2 * m) m : ℕ) : ℝ) / ((2 * (m : ℝ)) * (4 : ℝ) ^ m) * x ^ m
  let gfun : ℝ → ℝ := fun x => Real.log (2 / (1 + Real.sqrt (1 - x))) - Lpoly x
  have hLderiv : ∀ x : ℝ, HasDerivAt Lpoly
      (∑ m ∈ Finset.Icc 1 M,
        ((Nat.choose (2 * m) m : ℕ) : ℝ) / (2 * (4 : ℝ) ^ m) * x ^ (m - 1)) x := by
    intro x
    have h1 : HasDerivAt Lpoly
        (∑ m ∈ Finset.Icc 1 M,
          ((Nat.choose (2 * m) m : ℕ) : ℝ) / ((2 * (m : ℝ)) * (4 : ℝ) ^ m) *
            ((m : ℝ) * x ^ (m - 1))) x := by
      apply HasDerivAt.fun_sum
      intro m _
      exact (hasDerivAt_pow m x).const_mul _
    convert h1 using 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm_pos : 0 < m := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hp_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  have hlog_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun y => Real.log (2 / (1 + Real.sqrt (1 - y))))
        (1 / (2 * Real.sqrt (1 - x) * (1 + Real.sqrt (1 - x)))) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
    have hden_pos : 0 < 1 + Real.sqrt (1 - x) := by positivity
    have hsq_deriv : HasDerivAt (fun y => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have := hsub.sqrt (ne_of_gt h1x)
      convert this using 1; ring
    have hden_deriv : HasDerivAt (fun y => 1 + Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x :=
      hsq_deriv.const_add 1
    have hdiv_deriv : HasDerivAt (fun y => 2 / (1 + Real.sqrt (1 - y)))
        (2 * (1 / (2 * Real.sqrt (1 - x))) / (1 + Real.sqrt (1 - x)) ^ 2) x := by
      have hinv := hden_deriv.inv (ne_of_gt hden_pos)
      have h2 := hinv.const_mul (2 : ℝ)
      have hfun_eq : (fun y => 2 / (1 + Real.sqrt (1 - y))) = (fun y => 2 * (1 + Real.sqrt (1 - y))⁻¹) := by
        ext y; rw [div_eq_mul_inv]
      have hd_eq : 2 * (-(-(1 / (2 * Real.sqrt (1 - x)))) / (1 + Real.sqrt (1 - x)) ^ 2) =
          2 * (1 / (2 * Real.sqrt (1 - x))) / (1 + Real.sqrt (1 - x)) ^ 2 := by ring
      rw [hfun_eq, ← hd_eq]
      exact h2
    have hlog := hdiv_deriv.log (by positivity)
    convert hlog using 1
    field_simp
  have hmono : MonotoneOn gfun (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro x hx
      exact ((hlog_deriv x ⟨hx.1, lt_of_le_of_lt hx.2 ht1⟩).sub (hLderiv x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hlog_deriv x ⟨le_of_lt hx.1, lt_trans hx.2 ht1⟩).sub (hLderiv x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := lt_trans hx.2 ht1
      have hgd : HasDerivAt gfun
          (1 / (2 * Real.sqrt (1 - x) * (1 + Real.sqrt (1 - x))) -
            ∑ m ∈ Finset.Icc 1 M, ((Nat.choose (2 * m) m : ℕ) : ℝ) / (2 * (4 : ℝ) ^ m) * x ^ (m - 1)) x :=
        (hlog_deriv x ⟨le_of_lt hx0, hx1⟩).sub (hLderiv x)
      rw [hgd.deriv]
      have hB := q63 M (le_of_lt hx0) hx1
      have hsplit :
          ∑ m ∈ Finset.range (M + 1), ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ m =
          1 + x * ∑ m ∈ Finset.Icc 1 M,
            ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ (m - 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one, mul_one,
          add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m1 _ m2 _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      rw [hsplit] at hB
      have h1x : 0 < 1 - x := by linarith
      have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
      have hsq2 : Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1 - x := Real.mul_self_sqrt (le_of_lt h1x)
      have hident :
          1 / (2 * Real.sqrt (1 - x) * (1 + Real.sqrt (1 - x))) =
          ((Real.sqrt (1 - x))⁻¹ - 1) / (2 * x) := by
        field_simp
        nlinarith [hsq2]
      rw [hident]
      have hsum_half :
          ∑ m ∈ Finset.Icc 1 M, ((Nat.choose (2 * m) m : ℕ) : ℝ) / (2 * (4 : ℝ) ^ m) * x ^ (m - 1) =
          (1 / 2) * ∑ m ∈ Finset.Icc 1 M,
            ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ (m - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsum_half]
      have hbound :
          ∑ m ∈ Finset.Icc 1 M, ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ (m - 1) ≤
          ((Real.sqrt (1 - x))⁻¹ - 1) / x := by
        rw [le_div_iff₀ hx0]
        linarith
      have hbound2 :
          (1 / 2) * ∑ m ∈ Finset.Icc 1 M, ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ (m - 1) ≤
          ((Real.sqrt (1 - x))⁻¹ - 1) / (2 * x) := by
        calc
          (1 / 2) * ∑ m ∈ Finset.Icc 1 M, ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m * x ^ (m - 1)
              ≤ (1 / 2) * (((Real.sqrt (1 - x))⁻¹ - 1) / x) := by linarith
          _ = ((Real.sqrt (1 - x))⁻¹ - 1) / (2 * x) := by ring
      linarith
  have h0_le : gfun 0 ≤ gfun t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : gfun 0 = 0 := by
    simp only [gfun, Lpoly, sub_zero, Real.sqrt_one]
    have hsum0 : ∑ m ∈ Finset.Icc 1 M,
        ((Nat.choose (2 * m) m : ℕ) : ℝ) / ((2 * (m : ℝ)) * (4 : ℝ) ^ m) * (0 : ℝ) ^ m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [zero_pow (by omega), mul_zero]
    rw [hsum0]; norm_num
  linarith

private lemma q65 (M : ℕ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q26 * w ^ n ≤ Real.log (q57 w) := by
  have hfilt :
      ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q26 * w ^ n =
      ∑ m ∈ Finset.Icc 1 (M / 4),
        ((Nat.choose (2 * m) m : ℕ) : ℝ) / ((2 * (m : ℝ)) * (4 : ℝ) ^ m) * (w ^ 4) ^ m := by
    have hsub :
        ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n q26 * w ^ n =
        ∑ n ∈ (Finset.range (M + 1)).filter (fun n => 0 < n ∧ 4 ∣ n),
          PowerSeries.coeff n q26 * w ^ n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n _ hnot
      rw [Finset.mem_filter] at hnot
      have hcond : ¬ (0 < n ∧ 4 ∣ n) := fun h => hnot ⟨‹_›, h⟩
      simp [q26, hcond]
    rw [hsub]
    refine Finset.sum_bij (fun n _ => n / 4) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_Icc]; obtain ⟨_, hpos, ⟨k, hk⟩⟩ := hn; omega
    · intro n1 hn1 n2 hn2 h
      rw [Finset.mem_filter] at hn1 hn2
      obtain ⟨_, _, ⟨k1, hk1⟩⟩ := hn1
      obtain ⟨_, _, ⟨k2, hk2⟩⟩ := hn2
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨4 * m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, ⟨m, rfl⟩⟩
    · intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨_, hpos, ⟨k, hk⟩⟩ := hn
      simp only [q26, coeff_mk, hpos, show 4 ∣ n from ⟨k, hk⟩, and_self, ↓reduceIte]
      rw [← pow_mul, show 4 * (n / 4) = n by omega]
  rw [hfilt]
  have hw4_nn : 0 ≤ w ^ 4 := pow_nonneg (le_of_lt hw0) 4
  have hw4_lt : w ^ 4 < 1 := pow_lt_one₀ (le_of_lt hw0) hw1 (by norm_num)
  exact q64 (M / 4) hw4_nn hw4_lt

private lemma q66 :
    ∀ M : ℕ, ∀ w : ℝ, 0 < w → w < 1 →
      ∑ n ∈ Finset.range (M + 1), q48 n * w ^ n ≤ Real.log (2 / w) := by
  intro M
  induction M with
  | zero =>
    intro w hw0 hw1
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, q48, pow_zero, mul_one]
    exact Real.log_nonneg (by rw [le_div_iff₀ hw0]; linarith)
  | succ M ih =>
    intro w hw0 hw1
    have hstep :
        ∑ n ∈ Finset.range (M + 2), q48 n * w ^ n =
        (1 / 2) * (∑ n ∈ Finset.range (M + 2), PowerSeries.coeff n q26 * w ^ n) +
        (1 / 2) * ∑ k ∈ Finset.range (M + 1),
          q48 k * (∑ n ∈ Finset.range (M + 2), PowerSeries.coeff n (q24 ^ k) * w ^ n) := by
      have hterm : ∀ n ∈ Finset.range (M + 2),
          q48 n * w ^ n =
          (1 / 2) * (PowerSeries.coeff n q26 * w ^ n) +
          (1 / 2) * ∑ k ∈ Finset.range (M + 1), q48 k * (PowerSeries.coeff n (q24 ^ k) * w ^ n) := by
        intro n hn
        rw [Finset.mem_range] at hn
        cases n with
        | zero =>
          simp only [q48, q26, coeff_mk, lt_self_iff_false, false_and, ↓reduceIte, zero_mul,
            mul_zero, zero_add]
          symm
          rw [mul_eq_zero]; right
          apply Finset.sum_eq_zero
          intro k _
          cases k with
          | zero => simp [q48]
          | succ j =>
            rw [q1 q32 (j + 1) 0 (Nat.succ_pos j),
              zero_mul, mul_zero]
        | succ r =>
          rw [q48]
          have hsum_eq :
              ∑ k : Fin (r + 1), q48 k.1 * PowerSeries.coeff (r + 1) (q24 ^ k.1) =
              ∑ k ∈ Finset.range (M + 1), q48 k * PowerSeries.coeff (r + 1) (q24 ^ k) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => q48 k * PowerSeries.coeff (r + 1) (q24 ^ k))]
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro k _ hk
            rw [Finset.mem_range] at hk
            rw [q2 q32 q33 k (r + 1) (by omega),
              mul_zero]
          rw [hsum_eq, mul_add, add_mul]
          congr 1
          · ring
          · rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    rw [hstep]
    have hLT_le := q65 (M + 1) hw0 hw1
    have hF_le := q62 w hw0 hw1 (M + 1)
    have hF_nn : 0 ≤ ∑ j ∈ Finset.range (M + 2), PowerSeries.coeff j q24 * w ^ j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (q28 j) (pow_nonneg (le_of_lt hw0) j)
    have hsum_le :
        ∑ k ∈ Finset.range (M + 1),
          q48 k * (∑ n ∈ Finset.range (M + 2), PowerSeries.coeff n (q24 ^ k) * w ^ n) ≤
        ∑ k ∈ Finset.range (M + 1), q48 k * (q58 w) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      have hp1 := q56 q28 (le_of_lt hw0) (M + 1) k
      have hp2 : (∑ j ∈ Finset.range (M + 2), PowerSeries.coeff j q24 * w ^ j) ^ k ≤ (q58 w) ^ k :=
        pow_le_pow_left₀ hF_nn hF_le k
      exact mul_le_mul_of_nonneg_left (le_trans hp1 hp2) (q49 k)
    have hFr := q60 hw0 hw1
    have hih := ih (q58 w) hFr.1 hFr.2
    have hTpos : 0 < q57 w := by
      simp only [q57]
      have : 0 < 1 + Real.sqrt (1 - w ^ 4) := by positivity
      positivity
    have hlog_id :
        (1 / 2) * Real.log (q57 w) + (1 / 2) * Real.log (2 / q58 w) = Real.log (2 / w) := by
      have hprod : q57 w * (2 / q58 w) = (2 / w) ^ 2 := by
        simp only [q57, q58]
        have hden : 1 + Real.sqrt (1 - w ^ 4) ≠ 0 := by positivity
        field_simp
      have hFpos : 0 < q58 w := hFr.1
      have h1 : Real.log (q57 w) + Real.log (2 / q58 w) = Real.log ((2 / w) ^ 2) := by
        rw [← Real.log_mul (ne_of_gt hTpos) (by positivity), hprod]
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    linarith

-- ============================================================
-- Section 6: Final theorem OMA.solution
-- ============================================================

private lemma q67 (m : ℕ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    PowerSeries.coeff m (subst q50 (exp ℝ)) * w ^ m ≤ 2 / w := by
  rw [q6 q50 q51 m, Finset.sum_mul]
  have hL_nn : ∀ n, 0 ≤ PowerSeries.coeff n q50 := fun n => by simp [q50, q49]
  have hsum1 :
      ∑ d ∈ Finset.range (m + 1), (d.factorial : ℝ)⁻¹ * PowerSeries.coeff m (q50 ^ d) * w ^ m ≤
      ∑ d ∈ Finset.range (m + 1),
        (∑ n ∈ Finset.range (m + 1), q48 n * w ^ n) ^ d / (d.factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro d _
    have hsingle : PowerSeries.coeff m (q50 ^ d) * w ^ m ≤
        ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff n (q50 ^ d) * w ^ n := by
      apply Finset.single_le_sum (f := fun n => PowerSeries.coeff n (q50 ^ d) * w ^ n)
      · intro n _
        exact mul_nonneg (q54 hL_nn d n) (pow_nonneg (le_of_lt hw0) n)
      · exact Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hpow := q56 hL_nn (le_of_lt hw0) m d
    have heq_L : ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i q50 * w ^ i =
        ∑ n ∈ Finset.range (m + 1), q48 n * w ^ n := by
      refine Finset.sum_congr rfl fun n _ => by simp [q50]
    rw [heq_L] at hpow
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans hsingle hpow) (by positivity)
  have hLm_nn : 0 ≤ ∑ n ∈ Finset.range (m + 1), q48 n * w ^ n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (q49 n) (pow_nonneg (le_of_lt hw0) n)
  have hexp1 := Real.sum_le_exp_of_nonneg hLm_nn (m + 1)
  have hexp2 : Real.exp (∑ n ∈ Finset.range (m + 1), q48 n * w ^ n) ≤ Real.exp (Real.log (2 / w)) :=
    Real.exp_le_exp.mpr (q66 m w hw0 hw1)
  rw [Real.exp_log (by positivity)] at hexp2
  exact le_trans hsum1 (le_trans hexp1 hexp2)

end Z

theorem OMA.solution : type_of% @OMA.S_mo_496999.main := by
  intro a ha0 hsubst_int
  let Qz : ℤ⟦X⟧ := PowerSeries.mk a
  let Nz : ℤ⟦X⟧ := PowerSeries.mk fun k : ℕ =>
    if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0
  let Dz : ℤ⟦X⟧ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (1 : ℤ)
    else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0
  have hQz0 : PowerSeries.constantCoeff Qz = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Qz, ha0]
  have hhsQz : PowerSeries.HasSubst Qz := PowerSeries.HasSubst.of_constantCoeff_zero' hQz0
  -- Map the power series identity from Z[[X]] to R[[X]]
  let QR : ℝ⟦X⟧ := PowerSeries.mk fun k => (a k : ℝ)
  have hmapQ : PowerSeries.map (Int.castRingHom ℝ) Qz = QR := by
    ext k; simp [Qz, QR]
  have hmapN : PowerSeries.map (Int.castRingHom ℝ) Nz = Z.q12 := by
    ext k; simp only [Nz, Z.q12, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hmapD : PowerSeries.map (Int.castRingHom ℝ) Dz = Z.q13 := by
    ext k; simp only [Dz, Z.q13, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hsubst_R : PowerSeries.subst QR Z.q12 =
      PowerSeries.X * PowerSeries.subst QR Z.q13 := by
    have hm := congr_arg (PowerSeries.map (Int.castRingHom ℝ)) hsubst_int
    have hL : PowerSeries.map (Int.castRingHom ℝ) (PowerSeries.subst Qz Nz) =
        PowerSeries.subst QR Z.q12 := by
      change (MvPowerSeries.map (Int.castRingHom ℝ)) (PowerSeries.subst Qz Nz) = _
      rw [PowerSeries.map_subst hhsQz]
      change PowerSeries.subst (PowerSeries.map (Int.castRingHom ℝ) Qz)
        (PowerSeries.map (Int.castRingHom ℝ) Nz) = _
      rw [hmapQ, hmapN]
    have hR : PowerSeries.map (Int.castRingHom ℝ) (PowerSeries.X * PowerSeries.subst Qz Dz) =
        PowerSeries.X * PowerSeries.subst QR Z.q13 := by
      rw [map_mul, PowerSeries.map_X]
      congr 1
      change (MvPowerSeries.map (Int.castRingHom ℝ)) (PowerSeries.subst Qz Dz) = _
      rw [PowerSeries.map_subst hhsQz]
      change PowerSeries.subst (PowerSeries.map (Int.castRingHom ℝ) Qz)
        (PowerSeries.map (Int.castRingHom ℝ) Dz) = _
      rw [hmapQ, hmapD]
    rw [← hL, ← hR]
    exact hm
  have hQR0 : PowerSeries.constantCoeff QR = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [QR, ha0]
  have hhsQR : PowerSeries.HasSubst QR := PowerSeries.HasSubst.of_constantCoeff_zero' hQR0
  -- Rescale: R(w) = Q(w / 2)
  let halfX : ℝ⟦X⟧ := PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X
  have hhalf0 : PowerSeries.constantCoeff halfX = 0 := by simp [halfX]
  have hhsHalf : PowerSeries.HasSubst halfX := PowerSeries.HasSubst.of_constantCoeff_zero' hhalf0
  let R : ℝ⟦X⟧ := PowerSeries.subst halfX QR
  have hR_coeff : ∀ n : ℕ, PowerSeries.coeff n R = (a n : ℝ) / (2 : ℝ) ^ n := by
    intro n
    rw [Z.q3 hhalf0]
    have hpow : ∀ d : ℕ, PowerSeries.coeff n (halfX ^ d) = if n = d then (1 / 2 : ℝ) ^ d else 0 := by
      intro d
      rw [show halfX ^ d = PowerSeries.C ((1 / 2 : ℝ) ^ d) * PowerSeries.X ^ d by
        simp only [halfX, mul_pow, map_pow]]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hpow]
    rw [Finset.sum_eq_single n]
    · simp [QR, div_eq_mul_inv, inv_pow]
    · intro d _ hne; simp [Ne.symm hne]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hR0 : PowerSeries.constantCoeff R = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hR_coeff 0, ha0]; simp
  have hhsR : PowerSeries.HasSubst R := PowerSeries.HasSubst.of_constantCoeff_zero' hR0
  have hsubst_R2 : PowerSeries.C 2 * PowerSeries.subst R Z.q12 =
      PowerSeries.X * PowerSeries.subst R Z.q13 := by
    have h1 := congr_arg (PowerSeries.subst halfX) hsubst_R
    have hcN : PowerSeries.subst halfX (PowerSeries.subst QR Z.q12) =
        PowerSeries.subst R Z.q12 := by
      exact congr_fun (PowerSeries.subst_comp_subst hhsQR hhsHalf) Z.q12
    have hcD : PowerSeries.subst halfX (PowerSeries.subst QR Z.q13) =
        PowerSeries.subst R Z.q13 := by
      exact congr_fun (PowerSeries.subst_comp_subst hhsQR hhsHalf) Z.q13
    rw [hcN, PowerSeries.subst_mul hhsHalf, PowerSeries.subst_X hhsHalf, hcD] at h1
    calc
      PowerSeries.C 2 * PowerSeries.subst R Z.q12
          = PowerSeries.C 2 * (PowerSeries.C (1 / 2) * PowerSeries.X * PowerSeries.subst R Z.q13) := by
            rw [h1]
      _ = (PowerSeries.C 2 * PowerSeries.C (1 / 2)) * PowerSeries.X * PowerSeries.subst R Z.q13 := by ring
      _ = PowerSeries.X * PowerSeries.subst R Z.q13 := by
            rw [show PowerSeries.C (2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) = 1 by rw [← map_mul]; norm_num, one_mul]
  -- Apply theta duplication identities to get R^2 = subst F R
  let d : ℝ⟦X⟧ := PowerSeries.subst R Z.q13
  let n2 : ℝ⟦X⟧ := PowerSeries.subst (R ^ 2) Z.q12
  let d2 : ℝ⟦X⟧ := PowerSeries.subst (R ^ 2) Z.q13
  let t3 : ℝ⟦X⟧ := PowerSeries.subst (R ^ 2) Z.q14
  let t4 : ℝ⟦X⟧ := PowerSeries.subst (R ^ 2) Z.q15
  have hR20 : PowerSeries.constantCoeff (R ^ 2) = 0 := by simp [hR0]
  have hhsR2 : PowerSeries.HasSubst (R ^ 2) := PowerSeries.HasSubst.of_constantCoeff_zero' hR20
  have hhsX2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℝ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hR_th3 : PowerSeries.subst R Z.q14 = (1 + PowerSeries.X) * d := by
    rw [Z.q14, PowerSeries.subst_add hhsR, PowerSeries.subst_mul hhsR,
      PowerSeries.subst_C]
    change d + PowerSeries.C 2 * PowerSeries.subst R Z.q12 = (1 + PowerSeries.X) * d
    rw [hsubst_R2]; ring
  have hR_th4 : PowerSeries.subst R Z.q15 = (1 - PowerSeries.X) * d := by
    rw [Z.q15, PowerSeries.subst_sub hhsR, PowerSeries.subst_mul hhsR,
      PowerSeries.subst_C]
    change d - PowerSeries.C 2 * PowerSeries.subst R Z.q12 = (1 - PowerSeries.X) * d
    rw [hsubst_R2]; ring
  have hcomp3 : PowerSeries.subst R (PowerSeries.subst (PowerSeries.X ^ 2 : ℝ⟦X⟧) Z.q14) = t3 := by
    have := congr_fun (PowerSeries.subst_comp_subst hhsX2 hhsR) Z.q14
    rw [PowerSeries.subst_pow hhsR, PowerSeries.subst_X hhsR] at this
    exact this
  have hcomp4 : PowerSeries.subst R (PowerSeries.subst (PowerSeries.X ^ 2 : ℝ⟦X⟧) Z.q15) = t4 := by
    have := congr_fun (PowerSeries.subst_comp_subst hhsX2 hhsR) Z.q15
    rw [PowerSeries.subst_pow hhsR, PowerSeries.subst_X hhsR] at this
    exact this
  have ht3_sq : t3 ^ 2 = (1 + PowerSeries.X ^ 2) * d ^ 2 := by
    have h := congr_arg (PowerSeries.subst R) Z.q20
    rw [PowerSeries.subst_add hhsR, PowerSeries.subst_pow hhsR, PowerSeries.subst_pow hhsR,
      PowerSeries.subst_mul hhsR, PowerSeries.subst_C, PowerSeries.subst_pow hhsR,
      hR_th3, hR_th4, hcomp3] at h
    have hC2_ne : (PowerSeries.C (2 : ℝ) : ℝ⟦X⟧) ≠ 0 := by
      intro hz; have := congr_arg PowerSeries.constantCoeff hz; simp at this
    have h' : ((1 + PowerSeries.X) * d) ^ 2 + ((1 - PowerSeries.X) * d) ^ 2 =
        PowerSeries.C 2 * t3 ^ 2 := h
    have hc2 : PowerSeries.C (2 : ℝ) = 2 := by rw [map_ofNat]
    have h2 : PowerSeries.C 2 * (t3 ^ 2 - (1 + PowerSeries.X ^ 2) * d ^ 2) = 0 := by
      rw [hc2] at h' ⊢
      linear_combination -h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hC2_ne)
  have ht4_sq : t4 ^ 2 = (1 - PowerSeries.X ^ 2) * d ^ 2 := by
    have h := congr_arg (PowerSeries.subst R) Z.q21
    rw [PowerSeries.subst_mul hhsR, PowerSeries.subst_pow hhsR, hR_th3, hR_th4, hcomp4] at h
    linear_combination -h
  have ht3t4 : t3 * t4 = Z.q23 * d ^ 2 := by
    have hsq : (t3 * t4) ^ 2 = (Z.q23 * d ^ 2) ^ 2 := by
      calc
        (t3 * t4) ^ 2 = t3 ^ 2 * t4 ^ 2 := by ring
        _ = ((1 + PowerSeries.X ^ 2) * d ^ 2) * ((1 - PowerSeries.X ^ 2) * d ^ 2) := by
            rw [ht3_sq, ht4_sq]
        _ = (1 - PowerSeries.X ^ 4) * d ^ 4 := by ring
        _ = Z.q23 ^ 2 * d ^ 4 := by rw [Z.q37]
        _ = (Z.q23 * d ^ 2) ^ 2 := by ring
    have hfac : (t3 * t4 - Z.q23 * d ^ 2) * (t3 * t4 + Z.q23 * d ^ 2) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hc := congr_arg PowerSeries.constantCoeff h2
      have hd0 : PowerSeries.constantCoeff d = 1 := by
        rw [Z.q4 hR0, ← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [Z.q13]
      have ht30 : PowerSeries.constantCoeff t3 = 1 := by
        rw [Z.q4 hR20, ← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [Z.q14, Z.q13, Z.q12]
      have ht40 : PowerSeries.constantCoeff t4 = 1 := by
        rw [Z.q4 hR20, ← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [Z.q15, Z.q13, Z.q12]
      simp [hd0, ht30, ht40, Z.q31] at hc
  have ht3_def : t3 = d2 + PowerSeries.C 2 * n2 := by
    simp only [t3, d2, n2, Z.q14, PowerSeries.subst_add hhsR2,
      PowerSeries.subst_mul hhsR2, PowerSeries.subst_C]; rfl
  have ht4_def : t4 = d2 - PowerSeries.C 2 * n2 := by
    simp only [t4, d2, n2, Z.q15, PowerSeries.subst_sub hhsR2,
      PowerSeries.subst_mul hhsR2, PowerSeries.subst_C]; rfl
  have hd2_sq : PowerSeries.C 2 * d2 ^ 2 = (1 + Z.q23) * d ^ 2 := by
    have hsum : (t3 + t4) ^ 2 = t3 ^ 2 + t4 ^ 2 + 2 * (t3 * t4) := by ring
    rw [ht3_sq, ht4_sq, ht3t4, ht3_def, ht4_def] at hsum
    have hC2_ne : (PowerSeries.C (2 : ℝ) : ℝ⟦X⟧) ≠ 0 := by
      intro hz; have := congr_arg PowerSeries.constantCoeff hz; simp at this
    have hc2 : PowerSeries.C (2 : ℝ) = 2 := by rw [map_ofNat]
    have h2 : PowerSeries.C 2 * (PowerSeries.C 2 * d2 ^ 2 - (1 + Z.q23) * d ^ 2) = 0 := by
      rw [hc2] at hsum ⊢
      linear_combination hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hC2_ne)
  have hn2d2 : PowerSeries.C 4 * n2 * d2 = PowerSeries.X ^ 2 * d ^ 2 := by
    have hdiff : t3 ^ 2 - t4 ^ 2 = (t3 - t4) * (t3 + t4) := by ring
    rw [ht3_sq, ht4_sq, ht3_def, ht4_def] at hdiff
    have hC2_ne : (PowerSeries.C (2 : ℝ) : ℝ⟦X⟧) ≠ 0 := by
      intro hz; have := congr_arg PowerSeries.constantCoeff hz; simp at this
    have h2 : PowerSeries.C 2 * (PowerSeries.C 4 * n2 * d2 - PowerSeries.X ^ 2 * d ^ 2) = 0 := by
      have hc2 : PowerSeries.C (2 : ℝ) = 2 := by rw [map_ofNat]
      have hc4 : PowerSeries.C (4 : ℝ) = 4 := by rw [map_ofNat]
      rw [hc2] at hdiff
      rw [hc2, hc4]
      linear_combination -hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hC2_ne)
  have hR2_eq_ND : PowerSeries.C 2 * n2 = Z.q24 * d2 := by
    have hd2_ne : d2 ≠ 0 := by
      intro hz
      have hc := congr_arg PowerSeries.constantCoeff hz
      rw [Z.q4 hR20, ← PowerSeries.coeff_zero_eq_constantCoeff] at hc
      simp [Z.q13] at hc
    have hstep1 : PowerSeries.C 2 * (1 + Z.q23) * n2 * d2 =
        PowerSeries.X ^ 2 * d2 ^ 2 := by
      have hC2_ne : (PowerSeries.C (2 : ℝ) : ℝ⟦X⟧) ≠ 0 := by
        intro hz; have := congr_arg PowerSeries.constantCoeff hz; simp at this
      have hc2 : PowerSeries.C (2 : ℝ) = 2 := by rw [map_ofNat]
      have hc4 : PowerSeries.C (4 : ℝ) = 4 := by rw [map_ofNat]
      have hmul : PowerSeries.C 2 * (PowerSeries.C 2 * (1 + Z.q23) * n2 * d2 -
          PowerSeries.X ^ 2 * d2 ^ 2) = 0 := by
        rw [hc2]
        have h1 : (1 + Z.q23) * (PowerSeries.C 4 * n2 * d2) =
            PowerSeries.X ^ 2 * ((1 + Z.q23) * d ^ 2) := by
          rw [hn2d2]; ring
        rw [← hd2_sq, hc2, hc4] at h1
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hC2_ne)
    have hstep2 : PowerSeries.C 2 * (1 + Z.q23) * n2 = PowerSeries.X ^ 2 * d2 := by
      have : (PowerSeries.C 2 * (1 + Z.q23) * n2 - PowerSeries.X ^ 2 * d2) * d2 = 0 := by
        linear_combination hstep1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd2_ne)
    have hstep3 : PowerSeries.C 2 * (PowerSeries.C 2 * n2) =
        PowerSeries.C 2 * (Z.q24 * d2) := by
      calc
        PowerSeries.C 2 * (PowerSeries.C 2 * n2)
            = Z.q22 * (PowerSeries.C 2 * (1 + Z.q23) * n2) := by
              rw [show Z.q22 * (PowerSeries.C 2 * (1 + Z.q23) * n2) =
                PowerSeries.C 2 * (Z.q22 * (1 + Z.q23)) * n2 by ring,
                Z.q38]; ring
        _ = Z.q22 * (PowerSeries.X ^ 2 * d2) := by rw [hstep2]
        _ = PowerSeries.C 2 * (Z.q24 * d2) := by
              rw [Z.q24]
              have : PowerSeries.C (2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
                rw [← map_mul]; norm_num
              linear_combination -this * PowerSeries.X ^ 2 * Z.q22 * d2
    have hC2_ne : (PowerSeries.C (2 : ℝ) : ℝ⟦X⟧) ≠ 0 := by
      intro hz; have := congr_arg PowerSeries.constantCoeff hz; simp at this
    exact mul_left_cancel₀ hC2_ne hstep3
  have hhsF : PowerSeries.HasSubst Z.q24 :=
    PowerSeries.HasSubst.of_constantCoeff_zero' Z.q32
  have hFR_eq_ND : PowerSeries.C 2 * PowerSeries.subst (PowerSeries.subst Z.q24 R) Z.q12 =
      Z.q24 * PowerSeries.subst (PowerSeries.subst Z.q24 R) Z.q13 := by
    have h := congr_arg (PowerSeries.subst Z.q24) hsubst_R2
    rw [PowerSeries.subst_mul hhsF, PowerSeries.subst_C, PowerSeries.subst_mul hhsF,
      PowerSeries.subst_X hhsF] at h
    have hcN : PowerSeries.subst Z.q24 (PowerSeries.subst R Z.q12) =
        PowerSeries.subst (PowerSeries.subst Z.q24 R) Z.q12 :=
      congr_fun (PowerSeries.subst_comp_subst hhsR hhsF) Z.q12
    have hcD : PowerSeries.subst Z.q24 (PowerSeries.subst R Z.q13) =
        PowerSeries.subst (PowerSeries.subst Z.q24 R) Z.q13 :=
      congr_fun (PowerSeries.subst_comp_subst hhsR hhsF) Z.q13
    change PowerSeries.C 2 * PowerSeries.subst Z.q24 (PowerSeries.subst R Z.q12) =
      Z.q24 * PowerSeries.subst Z.q24 (PowerSeries.subst R Z.q13) at h
    rw [hcN, hcD] at h
    exact h
  have hR_sq_eq_FR : R ^ 2 = PowerSeries.subst Z.q24 R :=
    Z.q47 Z.q32 hR20
      (by rw [Z.q4 Z.q32, hR0])
      hR2_eq_ND hFR_eq_ND
  -- Define S such that R = (1/2) * X * S
  have hR1 : PowerSeries.coeff 1 R = 1 / 2 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hsubst_R2
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff,
      Z.q4 hR0,
      Z.q3 hR0] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, PowerSeries.coeff_one,
      Z.q12, Z.q13, PowerSeries.coeff_mk] at h1
    norm_num at h1
    linarith
  let S : ℝ⟦X⟧ := PowerSeries.mk fun n => 2 * PowerSeries.coeff (n + 1) R
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [S, hR1]
  have hR_eq_XS : R = PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X * S := by
    ext n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hR0]
    | succ k =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [S]
  have hS_sq : S ^ 2 = Z.q22 * PowerSeries.subst Z.q24 S := by
    have h := hR_sq_eq_FR
    rw [hR_eq_XS, PowerSeries.subst_mul hhsF, PowerSeries.subst_mul hhsF, PowerSeries.subst_C,
      PowerSeries.subst_X hhsF] at h
    change (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X * S) ^ 2 =
        PowerSeries.C (1 / 2 : ℝ) * Z.q24 * PowerSeries.subst Z.q24 S at h
    have hfac : (PowerSeries.C (1 / 4 : ℝ) * PowerSeries.X ^ 2) *
        (S ^ 2 - Z.q22 * PowerSeries.subst Z.q24 S) = 0 := by
      have hc : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) = PowerSeries.C (1 / 4 : ℝ) := by
        rw [← map_mul]; norm_num
      have h1 : (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X * S) ^ 2 =
          (PowerSeries.C (1 / 4 : ℝ) * PowerSeries.X ^ 2) * S ^ 2 := by
        rw [← hc]; ring
      have h2a : PowerSeries.C (1 / 2 : ℝ) * Z.q24 =
          (PowerSeries.C (1 / 4 : ℝ) * PowerSeries.X ^ 2) * Z.q22 := by
        rw [Z.q24, ← hc]; ring
      have h2 : PowerSeries.C (1 / 2 : ℝ) * Z.q24 *
          PowerSeries.subst Z.q24 S =
          (PowerSeries.C (1 / 4 : ℝ) * PowerSeries.X ^ 2) *
            (Z.q22 * PowerSeries.subst Z.q24 S) := by
        rw [h2a, mul_assoc]
      rw [h1, h2] at h
      linear_combination h
    have hne : (PowerSeries.C (1 / 4 : ℝ) * PowerSeries.X ^ 2 : ℝ⟦X⟧) ≠ 0 := by
      intro hz
      have h2 := congr_arg (PowerSeries.coeff 2) hz
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h2
      norm_num at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  -- Identify S = subst q50 (exp R)
  let S1 : ℝ⟦X⟧ := PowerSeries.subst Z.q50 (PowerSeries.exp ℝ)
  have hS10 : PowerSeries.constantCoeff S1 = 1 := by
    rw [Z.q4 Z.q51,
      PowerSeries.constantCoeff_exp]
  have hS1_sq : S1 ^ 2 = Z.q22 * PowerSeries.subst Z.q24 S1 := by
    have hFL0 : PowerSeries.constantCoeff (PowerSeries.subst Z.q24 Z.q50) = 0 := by
      rw [Z.q4 Z.q32,
        Z.q51]
    have hhsL : PowerSeries.HasSubst Z.q50 :=
      PowerSeries.HasSubst.of_constantCoeff_zero' Z.q51
    calc
      S1 ^ 2 = S1 * S1 := sq S1
      _ = PowerSeries.subst (Z.q50 + Z.q50) (PowerSeries.exp ℝ) :=
            (Z.q7 Z.q51
              Z.q51).symm
      _ = PowerSeries.subst (PowerSeries.C 2 * Z.q50) (PowerSeries.exp ℝ) := by
            congr 1
            have hc2 : PowerSeries.C (2 : ℝ) = 2 := by rw [map_ofNat]
            rw [hc2]; ring
      _ = PowerSeries.subst (Z.q26 + PowerSeries.subst Z.q24 Z.q50)
            (PowerSeries.exp ℝ) := by rw [Z.q52]
      _ = PowerSeries.subst Z.q26 (PowerSeries.exp ℝ) *
            PowerSeries.subst (PowerSeries.subst Z.q24 Z.q50)
              (PowerSeries.exp ℝ) :=
            Z.q7 Z.q35 hFL0
      _ = Z.q22 * PowerSeries.subst Z.q24 S1 := by
            rw [Z.q46]
            congr 1
            exact (congr_fun (PowerSeries.subst_comp_subst hhsL hhsF) (PowerSeries.exp ℝ)).symm
  have hS_eq : S = S1 := Z.q53 hS0 hS10 hS_sq hS1_sq
  -- Conclude 0 <= a n <= 2^n for every n >= 1
  intro n hn
  have hS_coeff_eq : PowerSeries.coeff (n - 1) S1 = 2 * ((a n : ℝ) / (2 : ℝ) ^ n) := by
    rw [← hS_eq]
    simp only [S, PowerSeries.coeff_mk, show n - 1 + 1 = n by omega, hR_coeff n]
  have hS_nn : 0 ≤ PowerSeries.coeff (n - 1) S1 := by
    rw [Z.q6 Z.q50 Z.q51]
    refine Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) ?_
    exact Z.q54 (fun k => by simp [Z.q50, Z.q49]) d (n - 1)
  have ha_nn_real : (0 : ℝ) ≤ (a n : ℝ) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [hS_coeff_eq] at hS_nn
    have : 0 ≤ (a n : ℝ) / (2 : ℝ) ^ n := by linarith
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hpow))
  have ha_nn : 0 ≤ a n := by exact_mod_cast ha_nn_real
  have ha_le_real : (a n : ℝ) ≤ (2 : ℝ) ^ n := by
    have hbound : ∀ w : ℝ, 0 < w → w < 1 → (a n : ℝ) * w ^ n ≤ (2 : ℝ) ^ n := by
      intro w hw0 hw1
      have h1 := Z.q67 (n - 1) hw0 hw1
      rw [hS_coeff_eq] at h1
      have hpow_w : w ^ n = w * w ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hpow2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2 : (a n : ℝ) / (2 : ℝ) ^ n * w ^ n ≤ 1 := by
        rw [hpow_w]
        calc
          (a n : ℝ) / (2 : ℝ) ^ n * (w * w ^ (n - 1))
              = (w / 2) * (2 * ((a n : ℝ) / (2 : ℝ) ^ n) * w ^ (n - 1)) := by ring
          _ ≤ (w / 2) * (2 / w) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := by field_simp
      calc
        (a n : ℝ) * w ^ n = (a n : ℝ) / (2 : ℝ) ^ n * w ^ n * (2 : ℝ) ^ n := by field_simp
        _ ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h2 (le_of_lt hpow2)
        _ = (2 : ℝ) ^ n := one_mul _
    -- Take limit along w_k = 1 - 1 / (k + 2) -> 1
    have htend : Filter.Tendsto (fun k : ℕ => (a n : ℝ) * (1 - 1 / ((k : ℝ) + 2)) ^ n)
        Filter.atTop (nhds ((a n : ℝ) * (1 : ℝ) ^ n)) := by
      apply Filter.Tendsto.const_mul
      apply Filter.Tendsto.pow
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        exact tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hle_lim : (a n : ℝ) * (1 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun k => ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hw0 : (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2) := by
        rw [sub_pos, div_lt_one hk_pos]; linarith
      have hw1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      exact hbound (1 - 1 / ((k : ℝ) + 2)) hw0 hw1
    simpa using hle_lim
  have ha_le : a n ≤ 2 ^ n := by exact_mod_cast ha_le_real
  rw [abs_of_nonneg ha_nn]
  exact ha_le
