import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1

-- Step LegendreConjecture.legendre_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `LegendreConjecture.legendre_conjecture.R1.H2.R1.H2.R1.H1`

Proves Chebyshev prime-power elimination inside `(n ^ 2, (n + 1) ^ 2)` for `n > 1000`:
1. No square `p ^ 2` lies strictly between `n ^ 2` and `(n + 1) ^ 2`.
2. For each exponent `m ≥ 3`, consecutive `m`-th powers satisfy
   `(p + 1) ^ m ≥ p ^ m + 3 * p ^ (m - 1)` and `p ^ m > n ^ 2` forces `p ^ (m - 1) ≥ n + 1`, so
   `(p + 1) ^ m > (n + 1) ^ 2`. Thus at most one prime `m`-th power lies in `(n ^ 2, (n + 1) ^ 2)`.
3. Consequently, if the interval contains no prime, the map `k ↦ k.factorization k.minFac` injects
   the prime powers in `Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n)` into
   `Finset.Icc 1 (Nat.log 2 ((n + 1) ^ 2))`, bounding `∑ Λ k` by
   `(Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log (n + 1)`.
4. Any prime `p ∈ [n ^ 2 + 1, n ^ 2 + 2 * n]` satisfies `p > 2`, hence `p % 2 = 1`, which gives
   `(n + (p - n ^ 2)) % 2 = 1` since `n ^ 2 % 2 = n % 2`.
-/

namespace OMA.LegendrePsiElimH1

open scoped Classical

private lemma pow_succ_sub_ge {p m : ℕ} (hm : 3 ≤ m) :
    p ^ m + 3 * p ^ (m - 1) ≤ (p + 1) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  clear hm
  induction k with
  | zero =>
    change p ^ 3 + 3 * p ^ 2 ≤ (p + 1) ^ 3
    have h : (p + 1) ^ 3 = p ^ 3 + 3 * p ^ 2 + 3 * p + 1 := by ring
    omega
  | succ k ih =>
    have h1 : k + 1 + 3 - 1 = k + 3 := by omega
    have h2 : k + 3 - 1 = k + 2 := by omega
    rw [h1]
    rw [h2] at ih
    have hmul : (p ^ (k + 3) + 3 * p ^ (k + 2)) * p ≤ (p + 1) ^ (k + 3) * (p + 1) :=
      Nat.mul_le_mul ih (Nat.le_succ p)
    have hlhs : (p ^ (k + 3) + 3 * p ^ (k + 2)) * p = p ^ (k + 1 + 3) + 3 * p ^ (k + 3) := by ring
    have hrhs : (p + 1) ^ (k + 3) * (p + 1) = (p + 1) ^ (k + 1 + 3) := by ring
    omega

private lemma not_lt_of_same_exp_in_gap {n m p₁ p₂ : ℕ} (hn : 1000 < n) (hm : 3 ≤ m)
    (hp₁pos : 0 < p₁) (h1 : n ^ 2 < p₁ ^ m) (h2 : p₂ ^ m < (n + 1) ^ 2) (hlt : p₁ < p₂) :
    False := by
  have hpred : n + 1 ≤ p₁ ^ (m - 1) := by
    by_cases hpn : n ≤ p₁
    · have h2le : 2 ≤ m - 1 := by omega
      have hnsq : n + 1 ≤ n ^ 2 := by
        rw [sq]
        have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      calc n + 1 ≤ n ^ 2 := hnsq
        _ ≤ p₁ ^ 2 := Nat.pow_le_pow_left hpn 2
        _ ≤ p₁ ^ (m - 1) := Nat.pow_le_pow_right hp₁pos h2le
    · have hsplit : p₁ * p₁ ^ (m - 1) = p₁ ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hmul : p₁ * n < p₁ * p₁ ^ (m - 1) := by
        calc p₁ * n < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = n ^ 2 := (sq n).symm
          _ < p₁ ^ m := h1
          _ = p₁ * p₁ ^ (m - 1) := hsplit.symm
      exact Nat.lt_of_mul_lt_mul_left hmul
  have hstep : p₁ ^ m + 3 * p₁ ^ (m - 1) ≤ (p₁ + 1) ^ m := pow_succ_sub_ge hm
  have hpow : (p₁ + 1) ^ m ≤ p₂ ^ m := Nat.pow_le_pow_left (by omega) m
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

private lemma prime_pow_in_gap_data {n k : ℕ} (hn : 1000 < n)
    (hk : k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n)) (hpp : IsPrimePow k) (hnp : ¬ k.Prime) :
    ∃ p m : ℕ, p.Prime ∧ 3 ≤ m ∧ p ^ m = k ∧ m ≤ Nat.log 2 ((n + 1) ^ 2) ∧
      k.factorization k.minFac = m ∧
      ArithmeticFunction.vonMangoldt k ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  obtain ⟨p, m, hp, hmpos, hpm⟩ := (isPrimePow_nat_iff k).mp hpp
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    rw [pow_one] at hpm
    exact hnp (hpm ▸ hp)
  have hm_ne2 : m ≠ 2 := by
    rintro rfl
    by_cases hpn : p ≤ n
    · have : p ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hpn 2
      omega
    · have : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  have hm3 : 3 ≤ m := by omega
  have hp_le : p ≤ n + 1 := by
    by_contra hgt
    have h1 : (n + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : p ^ 3 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm3
    have h3 : (n + 1) ^ 2 < (n + 1) ^ 3 := by
      have hpow3 : (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) := by ring
      have hpos2 : 0 < (n + 1) ^ 2 := pow_pos (by omega) 2
      have : (n + 1) ^ 2 * 1 < (n + 1) ^ 2 * (n + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos2
      omega
    omega
  have hm_le : m ≤ Nat.log 2 ((n + 1) ^ 2) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    have h2p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    omega
  have hmin : k.minFac = p := by
    rw [← hpm, Nat.pow_minFac (by omega), hp.minFac_eq]
  have hfac : k.factorization k.minFac = m := by
    rw [hmin, ← hpm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one]
  have hvm : ArithmeticFunction.vonMangoldt k ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [← hpm, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hp_le)
  exact ⟨p, m, hp, hm3, hpm, hm_le, hfac, hvm⟩

end OMA.LegendrePsiElimH1

open OMA.LegendrePsiElimH1 in
open scoped Classical in
theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hn hsum
  by_cases hex : ∃ p ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), p.Prime
  · obtain ⟨p, hpIcc, hp⟩ := hex
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hpIcc
    refine ⟨p - n ^ 2, by omega, by omega, ?_, ?_⟩
    · have hadd : n ^ 2 + (p - n ^ 2) = p := by omega
      have hp_ne2 : p ≠ 2 := by
        have h100 : 1000 ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hn (by decide)
        omega
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
      have hn2 : n ^ 2 % 2 = n % 2 := by
        rw [sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
      have hnd : (n ^ 2 + (p - n ^ 2)) % 2 = 1 := by rwa [hadd]
      rw [Nat.add_mod, hn2, ← Nat.add_mod] at hnd
      exact hnd
    · have hadd : n ^ 2 + (p - n ^ 2) = p := by omega
      rwa [hadd]
  · exfalso
    have hno : ∀ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ¬ k.Prime := fun k hk hkp =>
      hex ⟨k, hk, hkp⟩
    set S := (Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n)).filter IsPrimePow
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have hcard : S.card ≤ Nat.log 2 ((n + 1) ^ 2) := by
      calc S.card ≤ (Finset.Icc 1 (Nat.log 2 ((n + 1) ^ 2))).card := by
            refine Finset.card_le_card_of_injOn (fun k => k.factorization k.minFac) ?_ ?_
            · intro k hk
              obtain ⟨hkIcc, hpp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
              obtain ⟨_, m, _, hm3, _, hm_le, hfac, _⟩ :=
                prime_pow_in_gap_data hn hkIcc hpp (hno k hkIcc)
              simp only [Finset.mem_coe, Finset.mem_Icc, hfac]
              exact ⟨by omega, hm_le⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              obtain ⟨hk₁Icc, hpp₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
              obtain ⟨hk₂Icc, hpp₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
              obtain ⟨p₁, m₁, hp₁, hm₁, hpm₁, _, hfac₁, _⟩ :=
                prime_pow_in_gap_data hn hk₁Icc hpp₁ (hno k₁ hk₁Icc)
              obtain ⟨p₂, m₂, hp₂, hm₂, hpm₂, _, hfac₂, _⟩ :=
                prime_pow_in_gap_data hn hk₂Icc hpp₂ (hno k₂ hk₂Icc)
              have hm_eq : m₁ = m₂ := by rw [← hfac₁, ← hfac₂]; exact heq
              subst hm_eq
              obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Icc.mp hk₁Icc
              obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Icc.mp hk₂Icc
              have hp_eq : p₁ = p₂ := by
                rcases lt_trichotomy p₁ p₂ with hlt | heqp | hgt
                · exact absurd hlt (fun h => not_lt_of_same_exp_in_gap hn hm₁ hp₁.pos
                    (by omega) (by omega) h)
                · exact heqp
                · exact absurd hgt (fun h => not_lt_of_same_exp_in_gap hn hm₁ hp₂.pos
                    (by omega) (by omega) h)
              rw [← hpm₁, ← hpm₂, hp_eq]
        _ = Nat.log 2 ((n + 1) ^ 2) := by
            rw [Nat.card_Icc]
            omega
    have hlog_nonneg : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    have hbound :
        ∑ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ArithmeticFunction.vonMangoldt k ≤
          (Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
            symm
            exact Finset.sum_filter_of_ne fun k _ hk =>
              ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hk
        _ ≤ ∑ _k ∈ S, Real.log ((n + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            obtain ⟨hkIcc, hpp⟩ := Finset.mem_filter.mp hk
            obtain ⟨_, _, _, _, _, _, _, hvm⟩ :=
              prime_pow_in_gap_data hn hkIcc hpp (hno k hkIcc)
            exact hvm
        _ = (S.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlog_nonneg
    linarith
