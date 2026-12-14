import OMAReductions.R_oeis_a037225_R2_H2_R1

open scoped BigOperators

private def ratio (p : ℕ) : ℚ := ((p : ℚ) - 1) / p

private def threshold : ℚ := 18 / 19

private def capped (p : ℕ) : ℚ := min 1 (ratio p / threshold)

private def smallPrimes : Finset ℕ := {5, 7, 11, 13, 17}

private lemma ratio_nonneg (p : ℕ) : 0 ≤ ratio p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · norm_num [ratio]
  · have h : (1 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)

private lemma capped_nonneg (p : ℕ) : 0 ≤ capped p :=
  le_min zero_le_one (div_nonneg (ratio_nonneg p) (by norm_num [threshold]))

private lemma capped_eq_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hsmall : p ∉ smallPrimes) : capped p = 1 := by
  have h19 : 19 ≤ p := by
    by_contra! h
    interval_cases p <;> first | exact hsmall (by decide) | norm_num at hp
  have h19Q : (19 : ℚ) ≤ p := by exact_mod_cast h19
  have hpQ : (0 : ℚ) < p := by linarith
  apply min_eq_left
  apply (le_div_iff₀ (by norm_num [threshold])).mpr
  rw [one_mul]
  apply (le_div_iff₀ hpQ).mpr
  unfold threshold
  linarith

/-- Compare with the product of the ratios at 5, 7, 11, 13, 17 and 19.
Dividing by the ratio at 19 makes every factor outside the first five at least one. -/
private lemma six_prime_bound (s : Finset ℕ) (hsize : s.card ≤ 6)
    (hprime : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) : (1 / 2 : ℚ) < ∏ p ∈ s, ratio p := by
  have hcapped : (∏ p ∈ smallPrimes, capped p) ≤ ∏ p ∈ s, capped p := by
    calc
      (∏ p ∈ smallPrimes, capped p) = ∏ p ∈ s ∪ smallPrimes, capped p := by
        apply Finset.prod_subset (by simp)
        intro p hp hsmall
        have hpS : p ∈ s := (Finset.mem_union.mp hp).resolve_right hsmall
        exact capped_eq_one (hprime p hpS).1 (hprime p hpS).2 hsmall
      _ ≤ ∏ p ∈ s, capped p :=
        Finset.prod_le_prod_of_subset_of_le_one (by simp) (fun p _ => capped_nonneg p)
          (fun _ _ _ => min_le_left _ _)
  have hpower : threshold ^ 6 ≤ threshold ^ s.card :=
    pow_le_pow_of_le_one (by norm_num [threshold]) (by norm_num [threshold]) hsize
  have hfactor (p : ℕ) : threshold * capped p ≤ ratio p := by
    have hpos : 0 < threshold := by norm_num [threshold]
    calc
      _ ≤ threshold * (ratio p / threshold) := mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = ratio p := by field_simp
  calc
    (1 / 2 : ℚ) < threshold ^ 6 * ∏ p ∈ smallPrimes, capped p := by
      norm_num [threshold, smallPrimes, capped, ratio, Finset.prod_insert]
    _ ≤ threshold ^ s.card * ∏ p ∈ s, capped p :=
      mul_le_mul hpower hcapped (Finset.prod_nonneg fun p _ => capped_nonneg p)
        (pow_nonneg (by norm_num [threshold]) _)
    _ = ∏ p ∈ s, threshold * capped p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ p ∈ s, ratio p :=
      Finset.prod_le_prod (fun p _ => mul_nonneg (by norm_num [threshold]) (capped_nonneg p))
        (fun p _ => hfactor p)

/-- A squarefree odd integer with at most six prime factors, all at least five,
has totient strictly greater than half the integer. -/
theorem OMA.solution : OMA.R_oeis_a037225_R2_H2_R1.H1 := by
  intro n hsq h3 _ hcard heq
  let m := 2 * n + 1
  have hprime : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨hpPrime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hpPrime, ?_⟩
    have h2 : ¬ 2 ∣ m := by dsimp [m]; omega
    have hp2 := hpPrime.two_le
    by_contra! h5
    interval_cases p
    · exact h2 hpdvd
    · exact h3 hpdvd
    · norm_num at hpPrime
  have hlower := six_prime_bound m.primeFactors hcard hprime
  have hr : (∏ p ∈ m.primeFactors, ratio p) = (m.totient : ℚ) / (m : ℚ) := by
    calc
      _ = ∏ p ∈ m.primeFactors, (↑(p - 1) : ℚ) / (p : ℚ) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (by have := (hprime p hp).2; omega), Nat.cast_one, ratio]
      _ = (m.totient : ℚ) / (m : ℚ) := by
        rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
          ← OMA.R_oeis_a037225_R2.totient_eq_prod_of_squarefree hsq,
          Nat.prod_primeFactors_of_squarefree hsq]
  have hm : 0 < (m : ℚ) := by positivity
  rw [hr] at hlower
  have h := (lt_div_iff₀ hm).mp hlower
  have heqQ : (m.totient : ℚ) = n := by exact_mod_cast heq
  rw [heqQ] at h
  push_cast [m] at h
  linarith
