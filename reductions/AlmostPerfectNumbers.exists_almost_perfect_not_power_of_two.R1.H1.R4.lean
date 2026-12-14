import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1

/-!
Reduction `AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R4` of the
even non-power-of-two almost perfect number equation
`1 + (2^(a + 1) - 1) * σ 1 m = 2 * (2^a * m)` (`1 ≤ a`, `Odd m`, `1 < m`).

Unconditionally proves:
1. Exact coprimality `Nat.Coprime (2^(a + 1) - 1) m`.
2. Exact congruence `2^(a + 1) ∣ (σ 1 m - 1)` (from `σ 1 m = 1 + 2^(a + 1) * (σ 1 m - m)`).
3. `Odd (σ 1 m)`, which together with `Odd m` forces `Odd m.divisors.card` and hence
   `IsSquare m` (`m = k^2` with `Odd k`, `3 ≤ k`, eliminating all primes and non-squares).
4. For `a = 1`, `Coprime 3 (k^2)` eliminates `3 ∣ k`, forcing `5 ≤ k`.

Splits the remaining odd-square frontier into:
- `H1`: `a = 1` (`1 + 3 * σ 1 (k^2) = 4 * k^2`, `5 ≤ k`, `Odd k`, `¬ 3 ∣ k`, `4 ∣ σ 1 (k^2) - 1`).
- `H2`: `2 ≤ a` (`1 + (2^(a + 1) - 1) * σ 1 (k^2) = 2 * (2^a * k^2)`, `3 ≤ k`, `Odd k`,
  `Nat.Coprime (2^(a + 1) - 1) (k^2)`, `2^(a + 1) ∣ σ 1 (k^2) - 1`).
-/

-- Reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R4 of step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1
-- Credit: @danwahl

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4

open scoped ArithmeticFunction.sigma

private lemma coprime_mersenne_of_eq {a m : ℕ}
    (heq : 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)) :
    Nat.Coprime (2 ^ (a + 1) - 1) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (2 ^ (a + 1) - 1) m
  have hd1 : d ∣ (2 ^ (a + 1) - 1) * σ 1 m := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hd2 : d ∣ 2 * (2 ^ a * m) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) _
  have hd3 : d ∣ 1 := by
    have hsub : 2 * (2 ^ a * m) - (2 ^ (a + 1) - 1) * σ 1 m = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hd2 hd1
  exact Nat.eq_one_of_dvd_one hd3

private lemma pow_dvd_sigma_sub_one {a m : ℕ} (ha : 1 ≤ a) (hm : 1 < m)
    (heq : 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)) :
    2 ^ (a + 1) ∣ (σ 1 m - 1) := by
  have hpow_ge : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2a : 2 * 2 ^ a = 2 ^ (a + 1) := by ring
  have hsig_ge : m + 1 ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors_self m (by omega)
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1
      · exact hm_mem
    have hle := Finset.sum_le_sum_of_subset (f := fun d => d ^ 1) hsub
    rw [Finset.sum_pair (by omega : 1 ≠ m)] at hle
    simp only [pow_one] at hle ⊢
    omega
  have hmul : (2 ^ (a + 1) - 1) * σ 1 m + σ 1 m = 2 ^ (a + 1) * σ 1 m := by
    calc (2 ^ (a + 1) - 1) * σ 1 m + σ 1 m
        = (2 ^ (a + 1) - 1 + 1) * σ 1 m := by ring
      _ = 2 ^ (a + 1) * σ 1 m := by rw [Nat.sub_add_cancel hpow_ge]
  have hdiff : σ 1 m - 1 = 2 ^ (a + 1) * (σ 1 m - m) := by
    have h1 : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [← h2a]; ring
    have h2 : 2 ^ (a + 1) * (σ 1 m - m) + 2 ^ (a + 1) * m = 2 ^ (a + 1) * σ 1 m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  exact ⟨σ 1 m - m, hdiff⟩

private lemma odd_sigma_of_eq {a m : ℕ} (ha : 1 ≤ a) (hm : 1 < m)
    (heq : 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)) :
    Odd (σ 1 m) := by
  have hdvd := pow_dvd_sigma_sub_one ha hm heq
  have h2dvd : 2 ∣ (σ 1 m - 1) := dvd_trans (dvd_pow_self 2 (by omega : a + 1 ≠ 0)) hdvd
  rcases h2dvd with ⟨t, ht⟩
  have hpos : 1 ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    simpa using hle
  exact ⟨t, by omega⟩

private lemma isSquare_of_odd_sigma {m : ℕ} (hm : 1 < m) (hodd_m : Odd m)
    (hodd_s : Odd (σ 1 m)) : IsSquare m := by
  have hmod2 : σ 1 m % 2 = m.divisors.card % 2 := by
    rw [ArithmeticFunction.sigma_apply]
    have hsum : (∑ d ∈ m.divisors, d ^ 1) % 2 = (∑ d ∈ m.divisors, 1) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd_odd : Odd d := hodd_m.of_dvd_nat hdvd
      rcases hd_odd with ⟨t, rfl⟩
      simp
    simpa using hsum
  have hcard_odd : m.divisors.card % 2 = 1 := by
    rcases hodd_s with ⟨t, ht⟩
    omega
  by_contra hnsq
  let S1 := m.divisors.filter fun d => d < m / d
  let S2 := m.divisors.filter fun d => m / d < d
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hunion : S1 ∪ S2 = m.divisors := by
    ext d
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hne : d ≠ m / d := by
        intro heq
        apply hnsq
        refine ⟨d, ?_⟩
        calc m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
          _ = d * d := by rw [← heq]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr ⟨hd, hgt⟩
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd.1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
      have hq_mem : m / d ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩
      have hq_div : m / (m / d) = d := Nat.div_div_self hdvd (by omega)
      exact ⟨hq_mem, by rw [hq_div]; exact hd.2⟩
    · intro d1 h1 d2 h2 heq
      have h1d : d1 ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h1).1
      have h2d : d2 ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h2).1
      calc d1 = m / (m / d1) := (Nat.div_div_self h1d (by omega)).symm
        _ = m / (m / d2) := by rw [heq]
        _ = d2 := Nat.div_div_self h2d (by omega)
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hqd : q ∣ m := Nat.dvd_of_mem_divisors hq.1
      refine ⟨m / q, ?_, Nat.div_div_self hqd (by omega)⟩
      rw [Finset.mem_filter]
      have hmem : m / q ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqd, by omega⟩
      have hdiv : m / (m / q) = q := Nat.div_div_self hqd (by omega)
      exact ⟨hmem, by rw [hdiv]; exact hq.2⟩
  have hcard_eq : m.divisors.card = S1.card + S2.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- `a = 1` case (`2 * k^2`): `5 ≤ k`, `Odd k`, `¬ 3 ∣ k`, `4 ∣ σ 1 (k^2) - 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ¬ (3 ∣ k) → 4 ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)

/-- `2 ≤ a` case (`2^a * k^2`): `3 ≤ k`, `Odd k`, `Nat.Coprime (2^(a + 1) - 1) (k^2)`,
`2^(a + 1) ∣ σ 1 (k^2) - 1`. -/
def H2 : Prop :=
  ∀ a k : ℕ, 2 ≤ a → 3 ≤ k → Odd k →
    Nat.Coprime (2 ^ (a + 1) - 1) (k ^ 2) → 2 ^ (a + 1) ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (k ^ 2) = 2 * (2 ^ a * k ^ 2))

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1.H1 := by
  intro h1 h2 a m ha hodd hm heq
  have hcop : Nat.Coprime (2 ^ (a + 1) - 1) m := coprime_mersenne_of_eq heq
  have hdvd : 2 ^ (a + 1) ∣ (σ 1 m - 1) := pow_dvd_sigma_sub_one ha hm heq
  have hodd_s : Odd (σ 1 m) := odd_sigma_of_eq ha hm heq
  obtain ⟨k, hmk⟩ := isSquare_of_odd_sigma hm hodd hodd_s
  have hmsq : m = k ^ 2 := by rw [hmk, sq]
  subst hmsq
  have hk_odd : Odd k := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨t, rfl⟩
    rcases hodd with ⟨u, hu⟩
    have : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
    omega
  have hk3 : 3 ≤ k := by
    rcases hk_odd with ⟨t, rfl⟩
    by_contra hlt
    have ht0 : t = 0 := by omega
    subst ht0
    norm_num at hm
  by_cases ha1 : a = 1
  · subst ha1
    have hnd3 : ¬ (3 ∣ k) := by
      intro h3k
      have h3k2 : 3 ∣ k ^ 2 := dvd_pow h3k (by norm_num)
      have hcop3 : Nat.Coprime 3 (k ^ 2) := by simpa using hcop
      have := hcop3.gcd_eq_one
      have h3g : 3 ∣ Nat.gcd 3 (k ^ 2) := Nat.dvd_gcd (dvd_refl 3) h3k2
      rw [this] at h3g
      omega
    have hk5 : 5 ≤ k := by
      rcases hk_odd with ⟨t, rfl⟩
      by_contra hlt
      have ht1 : t = 1 := by omega
      subst ht1
      exact hnd3 ⟨1, by omega⟩
    have h4dvd : 4 ∣ (σ 1 (k ^ 2) - 1) := by simpa using hdvd
    have heq1 : 1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2 := by
      have : 2 ^ (1 + 1) - 1 = 3 := by norm_num
      have : 2 * (2 ^ 1 * k ^ 2) = 4 * k ^ 2 := by ring
      omega
    exact h1 k hk5 hk_odd hnd3 h4dvd heq1
  · exact h2 a k (by omega) hk3 hk_odd hcop hdvd heq

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4
