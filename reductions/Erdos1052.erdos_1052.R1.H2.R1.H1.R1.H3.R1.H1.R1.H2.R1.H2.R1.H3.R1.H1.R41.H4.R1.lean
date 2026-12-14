import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R41.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R41.H4
-- Credit: @Eloitor

/-
# Unitary perfect numbers with repeated 3 and 5

Write T for the repeated odd primes other than 3 and 5. We prove that
the exponent of 2 is at least 25 throughout this branch. Moreover, if
the exponent of 3 is four then the sum of reciprocals over T exceeds
1/200. In particular T cannot be empty in that case.

The second result uses the path estimate master_gen from the ancestor
reduction. A simple 41 must feed 7 and is itself fed by 3. This leaves
only three factors of 3 for the ends of the paths. We bound the other
ends by separating Mersenne primes, those with successor of the form
2^k * 5^j, and those whose successor has a factor in T. For the last
group we sum reciprocals after dividing by a prime in T. The estimate
is independent of the number and exponents of the primes in T.

Both remaining tasks ask only for a bound on the number of exact
prime powers p^e at most r, the number of distinct prime factors of n.
Indeed, for fixed B and large r, Chebyshev bounds the number in (r,Br]
by r/B. The reciprocal sum of all components above r is then at most
2/B. With boundedly many small components, their product of ratios
stays uniformly below two by the gap lemma credited below. Hence r is
bounded, and the ancestor finiteness theorem for fixed r applies.

H1 retains the large reciprocal sum case. H2 handles the small sum
case, where the exponent of 3 is now at least 44 and several prime
divisors and exponent classes have been excluded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (step_ge)

-- The extra repeated odd primes have large reciprocal sum.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 4 * u ∧ (u = 1 ∨ 11 ≤ u) ∧
      ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 7 ∣ u) →
    41 ∣ n → (n.factorization 41 % 2 = 1 → 7 ∣ n) →
    (n.factorization 41 % 4 = 2 → 29 ∈ S) →
    (n.factorization 41 % 8 = 4 → 137 ∣ n ∧ 10313 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    5 ∈ S → 25 ≤ padicValNat 2 n →
    1 / 200 < (∑ p ∈ (S.erase 3).erase 5, 1 / (p : ℚ)) → (n.primeFactors.filter (fun p => p ^ n.factorization p ≤ n.primeFactors.card)).card ≤ A

-- Small reciprocal sum forces the high exponent case and a sieve.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    41 ∣ n → (n.factorization 41 % 2 = 1 → 7 ∣ n) →
    (n.factorization 41 % 4 = 2 → 29 ∈ S) →
    (n.factorization 41 % 8 = 4 → 137 ∣ n ∧ 10313 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    5 ∈ S → 25 ≤ padicValNat 2 n →
    (∑ p ∈ (S.erase 3).erase 5, 1 / (p : ℚ)) ≤ 1 / 200 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 4 * u ∧ 11 ≤ u ∧
      ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 7 ∣ u ∧ ¬ 41 ∣ u) →
    4 ≤ n.factorization 5 → n.factorization 5 % 4 ≠ 2 → n.factorization 5 % 6 ≠ 3 →
    padicValNat 2 n % 20 ≠ 10 →
    (∀ p ∈ ({13,83,97,103,139,163,167,181,193} : Finset ℕ), ¬ p ∣ n) →
    (n.primeFactors.filter (fun p => p ^ n.factorization p ≤ n.primeFactors.card)).card ≤ A

-- We use the path estimate from the ancestor reduction. The edge from 41 to 7
-- is forced, and 41 is already supplied by 3. Other small primes have gaps
-- between themselves and their first possible parent.
theorem weights {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (h7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 41)
    (h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) :
    ∃ b : ℕ → ℚ,
      (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ b p ∧ b p ≤ ((p : ℚ) + 1) / (p - 1 : ℚ)) ∧
      (∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 → b c ≠ ((c : ℚ) + 1) / (c - 1 : ℚ) →
        (1 + 1 / (c : ℚ)) * b p ≤ b c) ∧
      b 3 = 1 ∧ b 7 = 48 / 41 ∧ b 11 = 8 / 7 ∧ b 17 = 12 / 11 ∧
      b 23 = 18 / 17 ∧ b 29 = 20 / 19 ∧ b 31 = 16 / 15 ∧ b 127 = 64 / 63 := by
  let b : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 48 / 41 else if p = 11 then 8 / 7 else
    if p = 17 then 12 / 11 else if p = 23 then 18 / 17 else if p = 29 then 20 / 19 else
    if p = 41 then 42 / 41 else ((p : ℚ) + 1) / (p - 1 : ℚ)
  have hb : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ b p ∧ b p ≤ ((p : ℚ) + 1) / (p - 1 : ℚ) := by
    intro p h
    have ne : p ≠ 3 := fun e => h3 (e ▸ h)
    simp only [b, if_neg ne]
    split_ifs with h7' h11 h17 h23 h29 h41'
    all_goals first | (subst p; norm_num) | exact ⟨one_add_le_B (hp p h).1.two_le, le_rfl⟩
  refine ⟨b, hb, ?_, by norm_num [b]⟩
  intro p h c hc hd hne
  have pp := (hp p h).1
  have ho : p % 2 = 1 := pp.eq_two_or_odd.resolve_left (hp p h).2
  have ne : c ≠ 3 := fun e => h3 (e ▸ hc)
  by_cases e : c = 7
  · subst c
    rw [h7 p h hd]
    norm_num [b]
  by_cases e11 : c = 11
  · subst c
    have h21 : p ≠ 21 := by rintro rfl; norm_num at pp
    exact step_ge (t := 43) (by decide) (by omega) (hb p h).2 (by norm_num [b])
  by_cases e17 : c = 17
  · subst c
    have h33 : p ≠ 33 := by rintro rfl; norm_num at pp
    exact step_ge (t := 67) (by decide) (by omega) (hb p h).2 (by norm_num [b])
  by_cases e23 : c = 23
  · subst c
    have h45 : p ≠ 45 := by rintro rfl; norm_num at pp
    have h91 : p ≠ 91 := by rintro rfl; norm_num at pp
    exact step_ge (t := 137) (by decide) (by omega) (hb p h).2 (by norm_num [b])
  by_cases e29 : c = 29
  · subst c
    have h57 : p ≠ 57 := by rintro rfl; norm_num at pp
    exact step_ge (t := 115) (by decide) (by omega) (hb p h).2 (by norm_num [b])
  have e41 : c ≠ 41 := fun eq => h41 p h (eq ▸ hd)
  exact (hne (by simp [b, ne, e, e11, e17, e23, e29, e41])).elim

-- Charged to the exponent of 3: 41 has already used one of four units.
-- Among the other leaves only 11 costs more than (53/50) per unit.
theorem three_cost {L : Finset ℕ} {b : ℕ → ℚ}
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q + 1)
    (hs : ∑ q ∈ L, (q + 1).factorization 3 ≤ 3)
    (hb : ∀ q ∈ L, 0 < b q ∧ b q ≤ ((q : ℚ) + 1) / (q - 1 : ℚ))
    (h11 : b 11 = 8 / 7) (h17 : b 17 = 12 / 11)
    (h23 : b 23 = 18 / 17) (h29 : b 29 = 20 / 19) :
    ∏ q ∈ L, b q ≤ 8 / 7 * (53 / 50) ^ 2 := by
  have aux : ∀ U : Finset ℕ, U ⊆ L → 11 ∉ U →
      ∏ q ∈ U, b q ≤ (53 / 50) ^ (∑ q ∈ U, (q + 1).factorization 3) := by
    intro U hu hne
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun q hq => (hb q (hu hq)).1.le) ?_
    intro q hq
    obtain ⟨hp, ht, hf, hd⟩ := hL q (hu hq)
    have hmod := leaf3_size hp ht hd
    have hh : q ≠ 11 := fun e => hne (e ▸ hq)
    by_cases h : q = 17
    · subst q
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 53/50)
        (two_le_fact3 (by decide : 17 + 1 ≠ 0) (by decide)))
      rw [h17]
      norm_num
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 53/50)
      (one_le_fact3 (by omega) hd))
    by_cases h' : q = 23
    · rw [h', h23]; norm_num
    by_cases h'' : q = 29
    · rw [h'', h29]; norm_num
    refine (hb q (hu hq)).2.trans ((B_anti (a := 35) (by decide) (by omega)).trans ?_)
    norm_num
  by_cases h : 11 ∈ L
  · have hs' : ∑ q ∈ L.erase 11, (q + 1).factorization 3 ≤ 2 := by
      have := Finset.add_sum_erase L (fun q => (q + 1).factorization 3) h
      have ht := one_le_fact3 (by decide : 11 + 1 ≠ 0) (by decide)
      omega
    rw [← Finset.mul_prod_erase L b h, h11]
    exact mul_le_mul_of_nonneg_left ((aux _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _)).trans
      (pow_le_pow_right₀ (by norm_num) hs')) (by norm_num)
  · refine (aux L (Finset.Subset.refl _) h).trans ((pow_le_pow_right₀ (by norm_num) hs).trans ?_)
    norm_num

-- If q+1 = 2^k * 5^j, the first few values of k are very often
-- composite after subtracting one. Shift the geometric tail accordingly.
theorem shifted_fiber (U : Finset ℕ) (u t : ℕ) (hu : 3 ≤ 2 ^ t * u)
    (hf : ∀ q ∈ U, ∃ k, t < k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ U, (((q : ℚ) + 1) / (q - 1 : ℚ)) ≤
      ((2 ^ t * u : ℕ) : ℚ) / (((2 ^ t * u : ℕ) : ℚ) - 2) := by
  apply fiber_bound hu
  intro q hq
  obtain ⟨k, hk, he⟩ := hf q hq
  refine ⟨k - t, by omega, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le, he]

theorem five_cost (L : Finset ℕ) (hp : ∀ q ∈ L, q.Prime)
    (hf : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / (q - 1 : ℚ)) ≤ 591 / 500 := by
  choose! K J h using hf
  let B := fun q : ℕ => ((q : ℚ) + 1) / (q - 1 : ℚ)
  let A := L.filter (fun q => q = 19 ∨ q = 79)
  let D := L.filter (fun q => ¬ (q = 19 ∨ q = 79))
  let E := D.filter (fun q => ¬ J q = 1)
  let F := E.filter (fun q => ¬ J q = 2)
  have hD : D ⊆ L := Finset.filter_subset _ _
  have hE : E ⊆ L := (Finset.filter_subset _ _).trans hD
  have hF : F ⊆ L := (Finset.filter_subset _ _).trans hE
  have pos : ∀ U : Finset ℕ, U ⊆ L → 0 ≤ ∏ q ∈ U, B q :=
    fun U hu => Finset.prod_nonneg fun q hq => B_nonneg (hp q (hu hq)).one_lt.le
  have ha : ∏ q ∈ A, B q ≤ 10/9 * (40/39) := by
    have sub : A ⊆ ({19,79} : Finset ℕ) := by
      intro q hq
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hq).2
    refine (Finset.prod_le_prod_of_subset_of_one_le (f := B) sub
      (fun q hq => B_nonneg (hp q (Finset.mem_filter.mp hq).1).one_lt.le) ?_).trans ?_
    · intro q hq _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> norm_num [B]
    · rw [Finset.prod_pair (by decide)]
      norm_num [B]
  have h1 : ∏ q ∈ D.filter (fun q => J q = 1), B q ≤ 320/319 := by
    refine (shifted_fiber _ 5 7 (by decide) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hd, hj⟩ := Finset.mem_filter.mp hq
    have hh := (Finset.mem_filter.mp hd).2
    have pp := hp q (hD hd)
    obtain ⟨hk, -, he⟩ := h q (hD hd)
    rw [hj, pow_one] at he
    refine ⟨K q, ?_, he⟩
    by_contra! hle
    interval_cases K q <;> apply_fun Nat.pred at he <;> norm_num at he <;> first | omega | (subst q; norm_num at pp)
  have h2 : ∏ q ∈ E.filter (fun q => J q = 2), B q ≤ 50/49 := by
    refine (shifted_fiber _ 25 2 (by decide) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨he', hj⟩ := Finset.mem_filter.mp hq
    have pp := hp q (hE he')
    obtain ⟨hk, -, he⟩ := h q (hE he')
    rw [hj] at he
    refine ⟨K q, ?_, he⟩
    by_contra! hle
    interval_cases K q <;> apply_fun Nat.pred at he <;> norm_num at he <;> subst q <;> norm_num at pp
  have h3 : ∏ q ∈ F.filter (fun q => J q = 3), B q ≤ 125/124 := by
    refine (shifted_fiber _ 125 1 (by decide) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hf', hj⟩ := Finset.mem_filter.mp hq
    have pp := hp q (hF hf')
    obtain ⟨hk, -, he⟩ := h q (hF hf')
    rw [hj] at he
    refine ⟨K q, ?_, he⟩
    by_contra! hle
    have hk1 : K q = 1 := by omega
    rw [hk1] at he
    have : q = 249 := by omega
    rw [this] at pp
    norm_num at pp
  have h4 : ∏ q ∈ F.filter (fun q => ¬ J q = 3), B q ≤ 625/622 := by
    refine (zleaf_bound (z := 5) (by decide) 4 (by decide) _ ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hf', h3'⟩ := Finset.mem_filter.mp hq
    obtain ⟨he', h2'⟩ := Finset.mem_filter.mp hf'
    have h1' := (Finset.mem_filter.mp he').2
    obtain ⟨hk, hj, he⟩ := h q (hE he')
    exact ⟨K q, J q, hk, by omega, he⟩
  have f : ∏ q ∈ F, B q ≤ 125/124 * (625/622) := by
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun q => J q = 3)]
    exact mul_le_mul h3 h4 (pos _ ((Finset.filter_subset _ _).trans hF)) (by norm_num)
  have e : ∏ q ∈ E, B q ≤ 50/49 * (125/124 * (625/622)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun q => J q = 2)]
    exact mul_le_mul h2 f (pos _ hF) (by norm_num)
  have d : ∏ q ∈ D, B q ≤ 320/319 * (50/49 * (125/124 * (625/622))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not D (fun q => J q = 1)]
    exact mul_le_mul h1 e (pos _ hE) (by norm_num)
  change ∏ q ∈ L, B q ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q = 19 ∨ q = 79)]
  exact (mul_le_mul ha d (pos _ hD) (by norm_num)).trans (by norm_num)

-- Charge a reciprocal to any prime divisor in D. After division by a
-- fixed prime the quotients are still distinct.
theorem charge (U D M : Finset ℕ)
    (h : ∀ u ∈ U, ∃ p ∈ D, p ∣ u ∧ u / p ∈ M) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ (∑ p ∈ D, 1 / (p : ℚ)) * ∑ v ∈ M, 1 / (v : ℚ) := by
  classical
  choose! g hg using h
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := D) (fun u hu => (hg u hu).1),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  let V := U.filter (fun u => g u = p)
  have div : ∀ u ∈ V, p * (u / p) = u ∧ u / p ∈ M := by
    intro u hu
    obtain ⟨hu', rfl⟩ := Finset.mem_filter.mp hu
    exact ⟨Nat.mul_div_cancel' (hg u hu').2.1, (hg u hu').2.2⟩
  have inj : Set.InjOn (fun u => u / p) (V : Set ℕ) := by
    intro u hu v hv he
    exact (div u hu).1.symm.trans ((congrArg (p * ·) he).trans (div v hv).1)
  have sub : V.image (fun u => u / p) ⊆ M := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (div u hu).2
  calc
    ∑ u ∈ V, 1 / (u : ℚ) =
        1 / (p : ℚ) * ∑ v ∈ V.image (fun u => u / p), 1 / (v : ℚ) := by
      rw [Finset.sum_image inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, (div u hu).1]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) (by positivity)

-- All prime factors lie in R. Removing one prime gives another member
-- of M. This bounds the sum without a restriction on the size of R.
theorem smooth_charge (R T U : Finset ℕ) (hr : ∑ p ∈ R, 1 / (p : ℚ) ≤ 141 / 200)
    (ht : ∑ p ∈ T, 1 / (p : ℚ) ≤ 1 / 200)
    (hu : ∀ u ∈ U, 0 < u ∧ (∀ p, p.Prime → p ∣ u → p ∈ R) ∧ ∃ p ∈ T, p ∣ u) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ 7 / 400 := by
  classical
  let M := (Finset.Icc 1 (U.sup id + 1)).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ∈ R)
  have incl : U ⊆ M := by
    intro u h
    have hu' : u ≤ U.sup id := Finset.le_sup (f := id) h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hu u h).1, by omega⟩, (hu u h).2.1⟩
  have quot : ∀ u ∈ M, ∀ p : ℕ, p ∣ u → u / p ∈ M := by
    intro u h p hp
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp h
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
    have hpos : 0 < p := Nat.pos_of_dvd_of_pos hp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hl hp) hpos, (Nat.div_le_self _ _).trans hh⟩,
      fun r hr hd => hf r hr (hd.trans (Nat.div_dvd_of_dvd hp))⟩
  have h1 : 1 ∈ M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    exact fun p hp hd => (hp.not_dvd_one hd).elim
  have bd := charge (M.erase 1) R M (by
    intro u h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
    have hp := Nat.minFac_prime hne
    have hd := Nat.minFac_dvd u
    exact ⟨_, (Finset.mem_filter.mp hm).2 _ hp hd, hd, quot u hm _ hd⟩)
  have pos : 0 ≤ ∑ v ∈ M, 1 / (v : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
  have lim : ∑ v ∈ M, 1 / (v : ℚ) ≤ 7 / 2 := by
    have he := Finset.add_sum_erase M (fun v => 1 / (v : ℚ)) h1
    norm_num only [Nat.cast_one, div_one] at he
    linarith [bd.trans (mul_le_mul_of_nonneg_right hr pos)]
  refine (charge U T M ?_).trans ((mul_le_mul ht lim pos (by norm_num)).trans (by norm_num))
  intro u h
  obtain ⟨p, hp, hd⟩ := (hu u h).2.2
  exact ⟨p, hp, hd, quot u (incl h) p hd⟩

-- Finite product version of the union bound.
theorem product_cost (U : Finset ℕ) (b f : ℕ → ℚ)
    (hb : ∀ q ∈ U, 1 ≤ b q ∧ (1 - f q) * b q ≤ 1) (hf : ∀ q ∈ U, 0 ≤ f q) :
    (1 - ∑ q ∈ U, f q) * ∏ q ∈ U, b q ≤ 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hh := hb a (Finset.mem_insert_self _ _)
    have hbu := fun q (h : q ∈ U) => hb q (Finset.mem_insert_of_mem h)
    have hfu := fun q (h : q ∈ U) => hf q (Finset.mem_insert_of_mem h)
    have s := Finset.sum_nonneg hfu
    have e : (1 - (f a + ∑ q ∈ U, f q)) * b a ≤ 1 - ∑ q ∈ U, f q := by
      nlinarith [hh.2, mul_le_mul_of_nonneg_left hh.1 s]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right e
      (Finset.prod_nonneg fun q h => zero_le_one.trans (hbu q h).1)).trans (ih hbu hfu)

theorem extra_cost (T L : Finset ℕ) (b : ℕ → ℚ)
    (ht : ∑ p ∈ T, 1 / (p : ℚ) ≤ 1 / 200)
    (hl : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q + 1 → p = 5 ∨ p ∈ T) ∧
      ∃ p ∈ T, p ∣ q + 1 ∧ p.Prime ∧ p ≠ 2)
    (hb : ∀ q ∈ L, 1 ≤ b q ∧ b q ≤ ((q : ℚ) + 1) / (q - 1 : ℚ)) :
    ∏ q ∈ L, b q ≤ 400 / 393 := by
  let R : Finset ℕ := insert 2 (insert 5 T)
  let m := fun q : ℕ => (q + 1) / 2
  have hr : ∑ p ∈ R, 1 / (p : ℚ) ≤ 141 / 200 := by
    have aux (p : ℕ) (D : Finset ℕ) : ∑ q ∈ insert p D, 1 / (q : ℚ) ≤
        1 / (p : ℚ) + ∑ q ∈ D, 1 / (q : ℚ) := by
      by_cases h : p ∈ D
      · rw [Finset.insert_eq_of_mem h]; exact le_add_of_nonneg_left (by positivity)
      · rw [Finset.sum_insert h]
    refine (aux 2 _).trans ((add_le_add_right ((aux 5 _).trans (add_le_add_right ht _)) _).trans ?_)
    norm_num
  have hm : ∀ q ∈ L, 2 * m q = q + 1 := by
    intro q hq
    have ho : q % 2 = 1 := (hl q hq).1.eq_two_or_odd.resolve_left (hl q hq).2.1
    unfold m
    omega
  have hs := smooth_charge R T (L.image m) hr ht (by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, _, hpr, p, hp, hd, pp, pn⟩ := hl q hq
    have he := hm q hq
    refine ⟨by omega, ?_, p, hp, (cop2 pp pn).dvd_of_dvd_mul_left (he.symm ▸ hd : p ∣ 2 * m q)⟩
    intro r pr dr
    by_cases h : r = 2
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr
      (hpr r pr h (by rw [← he]; exact dr.mul_left _)))))
  rw [Finset.sum_image (show Set.InjOn m (L : Set ℕ) from fun q hq r hr' e => by
    have := hm q hq
    have := hm r hr'
    omega)] at hs
  have prod := product_cost L b (fun q => 1 / (m q : ℚ)) (by
    intro q hq
    have he := hm q hq
    have he' : (2 : ℚ) * m q = q + 1 := by exact_mod_cast he
    have hq' := (hl q hq).1.one_lt
    have hm' : (1 : ℚ) ≤ m q := by exact_mod_cast (show 1 ≤ m q by omega)
    have hq'' : (1 : ℚ) < q := by exact_mod_cast hq'
    refine ⟨(hb q hq).1, (mul_le_mul_of_nonneg_left (hb q hq).2
      (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hm' |>.trans (by norm_num)))).trans ?_⟩
    field_simp
    rw [div_le_iff₀ (by linarith : 0 < (q : ℚ) - 1)]
    nlinarith) (fun _ _ => by positivity)
  have nn := Finset.prod_nonneg (s := L) (f := b) fun q hq => zero_le_one.trans (hb q hq).1
  nlinarith [mul_le_mul_of_nonneg_right hs nn]

theorem other_leaves {T L : Finset ℕ} {b : ℕ → ℚ}
    (ht : ∑ p ∈ T, 1 / (p : ℚ) ≤ 1 / 200)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hl : ∀ q ∈ L, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q + 1 → p = 5 ∨ p ∈ T)
    (hb : ∀ q ∈ L, 1 ≤ b q ∧ b q ≤ ((q : ℚ) + 1) / (q - 1 : ℚ))
    (h3 : b 3 = 1) (h7 : b 7 = 48 / 41) (h31 : b 31 = 16/15) (h127 : b 127 = 64/63) :
    ∏ q ∈ L, b q ≤ (48/41 * (16/15) * (64/63) * (2048/2047)) *
      (591/500) * (400/393) := by
  classical
  let test := fun q : ℕ => ∃ p ∈ T, p ∣ q + 1
  let V := L.filter (fun q => ¬ test q)
  let m := fun q : ℕ => ∃ k : ℕ, q + 1 = 2 ^ k
  have sub : V ⊆ L := Finset.filter_subset _ _
  have hx : ∏ q ∈ L.filter test, b q ≤ 400 / 393 := by
    refine extra_cost T _ b ht ?_ (fun q hq => hb q (Finset.mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hl', p, hpt, hd⟩ := Finset.mem_filter.mp hq
    exact ⟨(hp q hl').1, (hp q hl').2, hl q hl', p, hpt, hd, hT p hpt⟩
  have hm : ∏ q ∈ V.filter m, b q ≤ 48/41 * (16/15) * (64/63) * (2048/2047) := by
    have hh := mersenne_bound b (V.filter m)
      (fun q hq => (hp q (sub (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => by
        have h := hb q (sub (Finset.mem_filter.mp hq).1)
        exact ⟨zero_lt_one.trans_le h.1, h.2⟩)
      (by rw [h3, h7, h31, h127]; norm_num)
    rw [h3, h7, h31, h127, one_mul] at hh
    exact hh
  have hv : ∏ q ∈ V.filter (fun q => ¬ m q), b q ≤ 591 / 500 := by
    have sv : V.filter (fun q => ¬ m q) ⊆ L := (Finset.filter_subset _ _).trans sub
    refine (Finset.prod_le_prod (fun q hq => zero_le_one.trans (hb q (sv hq)).1)
      (fun q hq => (hb q (sv hq)).2)).trans (five_cost _ (fun q hq => (hp q (sv hq)).1) ?_)
    intro q hq
    obtain ⟨hqv, hnm⟩ := Finset.mem_filter.mp hq
    have hn := (Finset.mem_filter.mp hqv).2
    exact zleaf_form (z := 5) (by norm_num) (by decide)
      (hp q (sv hq)).1 (hp q (sv hq)).2 (fun p pp pn hd =>
        Finset.mem_singleton.mpr ((hl q (sv hq) p pp pn hd).resolve_right
          (fun ht' => hn ⟨p, ht', hd⟩))) hnm
  have v := mul_le_mul hm hv (Finset.prod_nonneg fun q hq =>
    zero_le_one.trans (hb q (sub (Finset.mem_filter.mp hq).1)).1) (by norm_num)
  rw [Finset.prod_filter_mul_prod_filter_not] at v
  rw [← Finset.prod_filter_mul_prod_filter_not L test, mul_comm]
  exact mul_le_mul v hx (Finset.prod_nonneg fun q hq =>
    zero_le_one.trans (hb q (Finset.mem_filter.mp hq).1).1) (by norm_num)

theorem kernel_cost {n : ℕ} {S T : Finset ℕ}
    (hs : S = insert 3 (insert 5 T)) (h3 : 3 ∉ T) (h5 : 5 ∉ T)
    (ht : ∑ p ∈ T, 1 / (p : ℚ) ≤ 1 / 200)
    (hp : ∀ p ∈ T, p.Prime ∧ 1 ≤ n.factorization p)
    (he : n.factorization 3 = 4) (hf : 4 ≤ n.factorization 5) :
    ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) ≤
        82/81 * (626/625) * (200/199) := by
  let f := fun p : ℕ => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have hb : ∀ p ∈ T, 1 ≤ f p ∧ (1 - 1 / (p : ℚ)) * f p ≤ 1 := by
    intro p h
    obtain ⟨pp, he'⟩ := hp p h
    have hpos : (0 : ℚ) < p := by exact_mod_cast pp.pos
    have ge : (p : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
      exact_mod_cast (show p ≤ p ^ n.factorization p by
        simpa using Nat.pow_le_pow_right pp.pos he')
    unfold f
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · field_simp
      linarith
  have nn : 0 ≤ ∏ p ∈ T, f p :=
    Finset.prod_nonneg fun p h => zero_le_one.trans (hb p h).1
  have bound : ∏ p ∈ T, f p ≤ 200 / 199 := by
    have pc := product_cost T f (fun p => 1 / (p : ℚ)) hb (fun _ _ => by positivity)
    linarith [mul_le_mul_of_nonneg_right ht nn]
  have h5' : f 5 ≤ 626 / 625 := by
    have ge : (625 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
      exact_mod_cast (show 5 ^ 4 ≤ 5 ^ n.factorization 5 from Nat.pow_le_pow_right (by decide) hf)
    unfold f
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith
  push_cast
  rw [← Finset.prod_div_distrib]
  change ∏ p ∈ S, f p ≤ _
  rw [hs, Finset.prod_insert (by simp [h3]), Finset.prod_insert h5, ← mul_assoc]
  have h3' : f 3 = 82 / 81 := by norm_num [f, he]
  rw [h3']
  exact mul_le_mul (mul_le_mul_of_nonneg_left h5' (by norm_num)) bound nn (by norm_num)

theorem three_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3 = 4) {L : Finset ℕ}
    (hs : ∀ q ∈ L, q ∈ n.primeFactors ∧ n.factorization q = 1)
    (h41 : 41 ∈ n.primeFactors) (he41 : n.factorization 41 = 1) (hout : 41 ∉ L) :
    ∑ q ∈ L, (q + 1).factorization 3 ≤ 3 := by
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have total : ∑ p ∈ n.primeFactors, f p = 4 := by
    have H := congrArg (fun m : ℕ => m.factorization 3) (prod_eq_two_mul h)
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply, he,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne (by decide), zero_add] at H
    exact H
  have sub : insert 41 L ⊆ n.primeFactors := Finset.insert_subset h41 fun p hp => (hs p hp).1
  have le : ∑ p ∈ insert 41 L, f p ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans total.le
  have e : ∑ p ∈ L, f p = ∑ p ∈ L, (p + 1).factorization 3 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [f, (hs p hp).2, pow_one, add_comm 1 p]
  have v : 1 ≤ f 41 := by
    unfold f
    rw [he41]
    exact one_le_fact3 (by decide) (by decide)
  rw [Finset.sum_insert hout, e] at le
  omega

theorem small_out {T : Finset ℕ} (ht : ∑ p ∈ T, 1 / (p : ℚ) ≤ 1 / 200)
    {p : ℕ} (hp : 0 < p) (hsmall : p < 200) : p ∉ T := by
  intro h
  have hle : 1 / (p : ℚ) ≤ 1 / 200 := (Finset.single_le_sum
    (f := fun q : ℕ => 1 / (q : ℚ)) (fun _ _ => by positivity) h).trans ht
  exact (one_div_lt_one_div_of_lt (by positivity : 0 < (p : ℚ)) (by exact_mod_cast hsmall)).not_ge hle

/- If the exponent of 3 is four, the repeated odd primes other than
3 and 5 must have substantial reciprocal sum. -/
set_option maxHeartbeats 1600000 in
theorem sparse_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : 3 ∈ S) (h5 : 5 ∈ S) (he : n.factorization 3 = 4)
    (ht : ∑ p ∈ (S.erase 3).erase 5, 1 / (p : ℚ) ≤ 1 / 200) :
    padicValNat 2 n ≤ 11 := by
  classical
  by_contra! hbig
  let T := (S.erase 3).erase 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S)
  have hn := h.2.ne'
  have hst : S = insert 3 (insert 5 T) := by
    unfold T
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨by decide, h5⟩), Finset.insert_erase h3]
  have smem : ∀ z ∈ S, z ∈ n.primeFactors := by
    intro z hz
    obtain ⟨pp, _, hd⟩ := (hS z).mp hz
    exact Nat.mem_primeFactors.mpr ⟨pp, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd, hn⟩
  have tsub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have out : ∀ z : ℕ, 0 < z → z < 200 → z ≠ 3 → z ≠ 5 → z ∉ S := by
    intro z hz hlt hne hn5 hs
    exact small_out ht hz hlt (Finset.mem_erase.mpr ⟨hn5, Finset.mem_erase.mpr ⟨hne, hs⟩⟩)
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have pp := Nat.prime_of_mem_primeFactors hr
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hrS ((hS r).mpr ⟨pp, hr2, (pp.pow_dvd_iff_le_factorization hn).mpr hle⟩)
    have := fact_pos hr
    omega
  have ps : ∀ p ∈ P, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    obtain ⟨hh, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hh
    exact ⟨hm, simple p hm hne hs⟩
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hh =>
    ⟨Nat.prime_of_mem_primeFactors (ps p hh).1, Finset.ne_of_mem_erase (Finset.mem_filter.mp hh).1⟩
  have dis : ∀ p ∈ P, p ∉ S := fun p hh => (Finset.mem_filter.mp hh).2
  have E := kernel_balance (N := S) h (two_dvd_of_isUnitaryPerfect h) simple
  have filt : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext p
    exact ⟨fun hh => (Finset.mem_filter.mp hh).2, fun hh => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨((hS p).mp hh).2.1, smem p hh⟩, hh⟩⟩
  rw [filt, fact2_eq] at E
  let K := ∏ z ∈ S, z ^ n.factorization z
  let K' := ∏ z ∈ S, (1 + z ^ n.factorization z)
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := by
    intro c pc hd
    obtain ⟨z, hz, hd'⟩ := (Prime.dvd_finsetProd_iff pc.prime _).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq pc ((hS z).mp hz).1).mp (pc.dvd_of_dvd_pow hd')
    rwa [eq]
  have hK0 : 0 < K := Finset.prod_pos fun p hh => pow_pos ((hS p).mp hh).1.pos _
  obtain ⟨_, _, unique, _, _, _, source, blocked⟩ := facts hp hK E
  have no7 := out 7 (by decide) (by decide) (by decide) (by decide)
  have no41 := out 41 (by decide) (by decide) (by decide) (by decide)
  have no13 := out 13 (by decide) (by decide) (by decide) (by decide)
  have d41 : 41 ∣ K' := by
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) h3)
    rw [he]; decide
  have mem41 := source 41 (by norm_num) (by decide) no41 d41
  have p7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 41 := fun p hh hd =>
    unique 7 (by norm_num) (by decide) no7 p hh 41 mem41 hd (by decide)
  have nf : ¬ 7 ∣ K' := fun hd =>
    blocked 7 (by norm_num) (by decide) no7 hd 41 mem41 (by decide)
  have d5 : 1 + 5 ^ n.factorization 5 ∣ K' :=
    Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) h5
  have hf : 4 ≤ n.factorization 5 := by
    have hlo := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn).mp
      ((hS 5).mp h5).2.2
    by_contra! hlt
    interval_cases n.factorization 5
    · have h13 := source 13 (by norm_num) (by decide) no13
        ((by decide : 13 ∣ 1 + 5 ^ 2).trans d5)
      exact absurd (p7 13 h13 (by decide)) (by decide)
    · exact nf ((by decide : 7 ∣ 1 + 5 ^ 3).trans d5)
  obtain ⟨b, hb, edge, b3, b7, b11, b17, b23, b29, b31, b127⟩ :=
    weights hp (fun hh => dis 3 hh h3) p7 (blocked 41 (by norm_num) (by decide) no41 d41)
  obtain ⟨L, sub, leaf, main⟩ := master_gen hp hK hK0 E b hb
    (fun p hh c hc hd _ hne => edge p hh c hc hd hne)
  have bound : ∀ q ∈ L, 1 ≤ b q ∧ b q ≤ ((q : ℚ) + 1) / (q - 1 : ℚ) := by
    intro q hq
    have hh := hb q (sub hq)
    exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) hh.1, hh.2⟩
  have noleaf : 41 ∉ L := fun hh => no7 (leaf 41 hh 7 (by norm_num) (by decide) (by decide))
  let A := L.filter (fun q => 3 ∣ q + 1)
  let C := L.filter (fun q => ¬ 3 ∣ q + 1)
  have sa : A ⊆ L := Finset.filter_subset _ _
  have sc : C ⊆ L := Finset.filter_subset _ _
  have bud := three_budget h he (L := A) (fun q hq => ps q (sub (sa hq)))
    (ps 41 mem41).1 (ps 41 mem41).2 (fun hh => noleaf (sa hh))
  have a : ∏ q ∈ A, b q ≤ 8 / 7 * (53 / 50) ^ 2 := by
    refine three_cost ?_ bud ?_ b11 b17 b23 b29
    · intro q hq
      have hh := sub (sa hq)
      exact ⟨(hp q hh).1, (hp q hh).2, fun e => dis q hh (e.symm ▸ h5), (Finset.mem_filter.mp hq).2⟩
    · exact fun q hq => ⟨zero_lt_one.trans_le (bound q (sa hq)).1, (bound q (sa hq)).2⟩
  have c := other_leaves (L := C) ht
    (fun p hh => ⟨((hS p).mp (tsub hh)).1, ((hS p).mp (tsub hh)).2.1⟩)
    (fun q hh => hp q (sub (sc hh))) (by
      intro q hh p pp pn hd
      have hmem := leaf q (sc hh) p pp pn hd
      rw [hst, Finset.mem_insert, Finset.mem_insert] at hmem
      exact hmem.resolve_left (fun e => (Finset.mem_filter.mp hh).2 (e ▸ hd)))
    (fun q hh => bound q (sc hh)) b3 b7 b31 b127
  have prod := mul_le_mul a c (Finset.prod_nonneg fun q hq =>
    zero_le_one.trans (bound q (sc hq)).1) (by norm_num)
  have psplit : (∏ q ∈ A, b q) * ∏ q ∈ C, b q = ∏ q ∈ L, b q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) b
  rw [psplit] at prod
  have kc := kernel_cost hst (fun hh => Finset.notMem_erase 3 S (Finset.mem_of_mem_erase hh))
    (Finset.notMem_erase _ _) ht
    (fun p hh => ⟨((hS p).mp (tsub hh)).1, fact_pos (smem p (tsub hh))⟩) he hf
  have tw : (1 : ℚ) + 1 / 2 ^ padicValNat 2 n ≤ 4097/4096 := by
    have ge : (4096 : ℚ) ≤ 2 ^ padicValNat 2 n :=
      le_trans (by norm_num : (4096 : ℚ) ≤ 2 ^ 12) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith [one_div_le_one_div_of_le (by norm_num) ge]
  have final := mul_le_mul (mul_le_mul tw kc (by positivity) (by norm_num)) prod
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (bound q hq).1) (by norm_num)
  exact (not_lt_of_ge (main.trans final)) (by norm_num)

-- Each odd prime power costs at least one factor of two in the product
-- formula. For a simple prime count up to four such factors. Only a
-- small finite set of primes can beat the rate 98/97 per factor of two.
set_option maxHeartbeats 1200000 in
theorem price_table :
    ∃ w : ℕ → ℚ, (∀ p : ℕ, 1 ≤ w p) ∧
      (∀ p e : ℕ, p.Prime → 7 ≤ p → 1 ≤ e →
        1 + 1 / (p : ℚ) ^ e ≤ (98/97 : ℚ) ^ (1 + p ^ e).factorization 2 * w p) ∧
      (∀ V : Finset ℕ, (∀ p ∈ V, p.Prime ∧ 7 ≤ p) →
        ∏ p ∈ V, w p ≤ 149 / 100) := by
  let k := fun p : ℕ => if 16 ∣ 1 + p then 4 else if 8 ∣ 1 + p then 3
    else if 4 ∣ 1 + p then 2 else 1
  let w := fun p : ℕ => max (1 : ℚ) ((1 + 1 / (p : ℚ)) / (98/97 : ℚ) ^ k p)
  have hw : ∀ p : ℕ, 1 ≤ w p := fun p => le_max_left _ _
  refine ⟨w, hw, ?_, ?_⟩
  · intro p e pp hp he
    have ho := pp.odd_of_ne_two (by omega)
    have hd : 2 ∣ 1 + p ^ e := by rw [add_comm, ← even_iff_two_dvd]; exact ho.pow.add_one
    have hpos : 0 < (p : ℚ) := by exact_mod_cast pp.pos
    have hk : 1 ≤ (1 + p ^ e).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by positivity) hd
    by_cases h : e = 1
    · subst e
      rw [pow_one] at hd hk ⊢
      rw [pow_one]
      have hkp : k p ≤ (1 + p).factorization 2 := by
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).mp
        unfold k
        split_ifs <;> assumption
      have hh := (div_le_iff₀ (by positivity : 0 < (98/97 : ℚ) ^ k p)).mp
        (show (1 + 1 / (p : ℚ)) / (98/97 : ℚ) ^ k p ≤ w p from le_max_right _ _)
      rw [mul_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkp)
        (zero_le_one.trans (hw p)))
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 98/97) hk
    rw [pow_one] at hh
    have ge : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ e :=
      pow_le_pow_right₀ (by exact_mod_cast pp.pos) (by omega)
    have bound := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (p : ℚ)^2) ge
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (zero_le_one.trans (hw p)))
    by_cases h7 : p = 7
    · subst p
      refine (add_le_add_right bound 1).trans ?_
      norm_num [w, k]
    have h11 : 11 ≤ p := by
      by_contra! hlt
      interval_cases p <;> first | omega | norm_num at pp
    have ge' : (121 : ℚ) ≤ (p : ℚ)^2 := by
      exact_mod_cast (show 11 ^ 2 ≤ p ^ 2 from Nat.pow_le_pow_left h11 2)
    linarith [one_div_le_one_div_of_le (by norm_num) ge', hw p]
  · intro V hv
    let B : Finset ℕ := {7,11,13,17,19,23,29,37,41,43,53,61,73,89}
    have table : ∀ p : Fin 97, 7 ≤ p.val → p.val.Prime → p.val ∉ B → w p.val = 1 := by
      unfold w k B
      decide +kernel
    have ext : ∀ p ∈ V, p ∉ B → w p = 1 := by
      intro p h hn
      obtain ⟨pp, hp⟩ := hv p h
      by_cases hl : p < 97
      · exact table ⟨p, hl⟩ hp pp hn
      have hk : 1 ≤ k p := by unfold k; split_ifs <;> decide
      have he := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 98/97) hk
      have ge : (97 : ℚ) ≤ p := by exact_mod_cast (le_of_not_gt hl)
      apply max_eq_left
      rw [div_le_iff₀ (by positivity)]
      linarith [one_div_le_one_div_of_le (by norm_num) ge]
    have eq : ∏ p ∈ V ∩ B, w p = ∏ p ∈ V, w p := by
      apply Finset.prod_subset (Finset.inter_subset_left)
      exact fun p hp hn => ext p hp (fun h => hn (Finset.mem_inter.mpr ⟨hp, h⟩))
    rw [← eq]
    refine (Finset.prod_le_prod_of_subset_of_one_le (f := w) Finset.inter_subset_right
      (fun p _ => zero_le_one.trans (hw p)) (fun p _ _ => hw p)).trans ?_
    unfold B w k
    decide +kernel

theorem abundance_eq_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ((1 : ℚ) + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  have hn := h.2.ne'
  let f := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ) ^ n.factorization p
  change ∏ p ∈ n.primeFactors, f p = 2
  have eq : ∀ p ∈ n.primeFactors, f p =
      (↑(1 + p ^ n.factorization p : ℕ) : ℚ) / ↑(p ^ n.factorization p : ℕ) := by
    intro p hp
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold f
    push_cast
    field_simp
    ring
  rw [Finset.prod_congr rfl eq, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    prod_eq_two_mul h, prod_primeFactors_pow_self hn]
  push_cast
  field_simp

set_option maxHeartbeats 1300000 in
theorem lower_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : 4 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5) (h41 : 41 ∣ n) :
    25 ≤ padicValNat 2 n := by
  classical
  have hn := h.2.ne'
  have m2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have m41 : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h41, hn⟩
  let V := ((n.primeFactors.erase 2).erase 3).erase 5
  have m3' : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, m3⟩
  have m5' : 5 ∈ (n.primeFactors.erase 2).erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, m5⟩⟩
  have m41' : 41 ∈ V := by simp [V, m41]
  have hv : ∀ p ∈ V, p.Prime ∧ 7 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    simp only [V, Finset.mem_erase] at hp
    have pp := Nat.prime_of_mem_primeFactors hp.2.2.2
    refine ⟨pp, ?_, fact_pos hp.2.2.2⟩
    by_contra! hlt
    interval_cases p <;> first | omega | norm_num at pp
  let c := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have odd_cost : ∀ p ∈ n.primeFactors, p ≠ 2 → 1 ≤ c p := by
    intro p hp hne
    have ho := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne
    apply Nat.prime_two.factorization_pos_of_dvd (by positivity)
    rw [add_comm, ← even_iff_two_dvd]
    exact ho.pow.add_one
  have budget : c 2 + (c 3 + (c 5 + ∑ p ∈ V, c p)) = 1 + padicValNat 2 n := by
    have eq := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul h)
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
      Nat.prime_two.factorization_self, fact2_eq] at eq
    change ∑ p ∈ n.primeFactors, c p = _ at eq
    rw [← Finset.add_sum_erase _ c m2, ← Finset.add_sum_erase _ c m3',
      ← Finset.add_sum_erase _ c m5'] at eq
    exact eq
  have h3' := odd_cost 3 m3 (by decide)
  have h5' := odd_cost 5 m5 (by decide)
  have h41' : 1 ≤ ∑ p ∈ V, c p := (odd_cost 41 m41 (by decide)).trans
    (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) m41')
  have ha : 2 ≤ padicValNat 2 n := by omega
  have van : ∑ p ∈ V, c p ≤ padicValNat 2 n - 1 := by omega
  let f := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ) ^ n.factorization p
  have total : ∏ p ∈ n.primeFactors, f p = 2 := abundance_eq_two h
  rw [← Finset.mul_prod_erase _ f m2, ← Finset.mul_prod_erase _ f m3',
    ← Finset.mul_prod_erase _ f m5'] at total
  obtain ⟨w, hw, price, table⟩ := price_table
  have pos : ∀ p : ℕ, 0 ≤ f p := by intro p; unfold f; positivity
  have rest : ∏ p ∈ V, f p ≤ (98/97 : ℚ) ^ (padicValNat 2 n - 1) * (149/100) := by
    have le : ∏ p ∈ V, f p ≤ ∏ p ∈ V, ((98/97 : ℚ) ^ c p * w p) :=
      Finset.prod_le_prod (fun p _ => pos p) (fun p hp =>
        price p _ (hv p hp).1 (hv p hp).2.1 (hv p hp).2.2)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at le
    exact le.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) van)
      (table V (fun p hp => ⟨(hv p hp).1, (hv p hp).2.1⟩))
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (hw p)) (by positivity))
  have small3 : f 3 ≤ 82/81 := by
    have le := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3^4)
      (pow_le_pow_right₀ (by norm_num) h3)
    unfold f
    push_cast
    linarith
  have small5 : f 5 ≤ 26/25 := by
    have le := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 5^2)
      (pow_le_pow_right₀ (by norm_num) h5)
    unfold f
    push_cast
    linarith
  have final := mul_le_mul_of_nonneg_left (mul_le_mul small3
    (mul_le_mul small5 rest (Finset.prod_nonneg fun p _ => pos p) (by norm_num))
    (mul_nonneg (pos 5) (Finset.prod_nonneg fun p _ => pos p)) (by norm_num)) (pos 2)
  change f 2 * (f 3 * (f 5 * ∏ p ∈ V, f p)) = 2 at total
  rw [total] at final
  unfold f at final
  rw [fact2_eq, Nat.cast_ofNat] at final
  by_contra! hlt
  interval_cases padicValNat 2 n <;> norm_num at final

-- Distinct factors of the unitary divisor sum cannot supply the same
-- odd prime if its square does not divide n.
theorem single_source {n p q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p ≠ 2) (hs : ¬ p ^ 2 ∣ n)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hd : p ∣ 1 + q ^ n.factorization q) (he : p ∣ 1 + r ^ n.factorization r) : q = r := by
  by_contra ne
  exact hs ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr
    (le_fact_of_sq h.2.ne' pp pn (two_src h hq hr ne hd he)))

theorem simple_exp {n p : ℕ} (hn : n ≠ 0) (pp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have := pp.factorization_pos_of_dvd hn hd
  rw [pp.pow_dvd_iff_le_factorization hn] at hs
  omega

theorem collision_7 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (h41 : 41 ∣ n) (h13 : 13 ∣ n) : 41 ^ 2 ∣ n ∨ 13 ^ 2 ∣ n ∨ 7 ^ 2 ∣ n := by
  by_contra! hno
  have e41 := simple_exp h.2.ne' (by norm_num : Nat.Prime 41) h41 hno.1
  have e13 := simple_exp h.2.ne' (by norm_num : Nat.Prime 13) h13 hno.2.1
  have eq := single_source h (by norm_num : Nat.Prime 7) (by decide) hno.2.2
    (Nat.mem_primeFactors.mpr ⟨by norm_num, h41, h.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨by norm_num, h13, h.2.ne'⟩)
    (by rw [e41]; decide) (by rw [e13]; decide)
  omega

theorem exclude_two_mod_four (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (h41 : 41 ∣ n) (h5 : 5 ∣ n) (he : n.factorization 5 % 4 = 2) :
    41 ^ 2 ∣ n ∨ 13 ^ 2 ∣ n ∨ 7 ^ 2 ∣ n :=
  collision_7 n h h41 (Erdos1052H1H2H2R1.factor_dvd_n h (by norm_num) h5 (by norm_num)
    (by decide) (d := 2) he (by decide))

-- With no other repeated prime below 200, descend along divisors of
-- p+1. The unique sources of 7 and 41 forbid nine small primes.
theorem sieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h41 : 41 ∣ n)
    {u : ℕ} (hu : Odd u) (he : n.factorization 3 = 4 * u)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → p < 200 → ¬ p ^ 2 ∣ n) :
    ¬ 41 ∣ u ∧ n.factorization 5 % 4 ≠ 2 ∧ n.factorization 5 % 6 ≠ 3 ∧
    padicValNat 2 n % 20 ≠ 10 ∧
    ∀ p ∈ ({13,83,97,103,139,163,167,181,193} : Finset ℕ), ¬ p ∣ n := by
  have hn := h.2.ne'
  have ss7 := hs 7 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have ss41 := hs 41 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have ss13 := hs 13 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have m41 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 41), h41, hn⟩
  have e41 := simple_exp hn (by norm_num) h41 ss41
  have d7 : 7 ∣ 1 + 41 ^ n.factorization 41 := by rw [e41]; decide
  obtain ⟨k, hk⟩ := hu
  have hmod : n.factorization 3 % (2 * 4) = 4 := by omega
  have d41 : 41 ∣ 1 + 3 ^ n.factorization 3 :=
    (by decide : 41 ∣ 1 + 3 ^ 4).trans (one_add_pow_dvd_of_odd_mul hmod)
  have u41 : ¬ 41 ∣ u := by
    intro hd
    have hm : n.factorization 3 % (2 * 164) = 164 := by omega
    exact ss41 (Erdos1052H1H2H2R1.sq_dvd_n h Nat.prime_three h3 (by norm_num)
      (by decide) hm (by decide))
  have no52 : n.factorization 5 % 4 ≠ 2 := fun hh =>
    ss7 (((exclude_two_mod_four n h h41 h5 hh).resolve_left ss41).resolve_left ss13)
  have no53 : n.factorization 5 % 6 ≠ 3 := by
    intro hh
    have dv : 7 ∣ 1 + 5 ^ n.factorization 5 :=
      (by decide : 7 ∣ 1 + 5 ^ 3).trans (one_add_pow_dvd_of_odd_mul (e0 := 3) hh)
    have := single_source h (by norm_num) (by decide) ss7 m41
      (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn⟩) d7 dv
    omega
  have no2 : padicValNat 2 n % 20 ≠ 10 := by
    intro hh
    rw [← fact2_eq] at hh
    have dv : 41 ∣ 1 + 2 ^ n.factorization 2 :=
      (by decide : 41 ∣ 1 + 2 ^ 10).trans (one_add_pow_dvd_of_odd_mul (e0 := 10) hh)
    have := single_source h (by norm_num) (by decide) ss41 m3
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩) d41 dv
    omega
  refine ⟨u41, no52, no53, no2, ?_⟩
  have no13 : ¬ 13 ∣ n := fun hd => ss7 (((collision_7 n h h41 hd).resolve_left ss41).resolve_left ss13)
  have block : ∀ p : ℕ, p.Prime → 7 < p → p < 200 → p ≠ 41 →
      (7 ∣ 1 + p ∨ 41 ∣ 1 + p ∨ 13 ∣ 1 + p) → ¬ p ∣ n := by
    intro p pp hg hl ne hd hpn
    have mem := Nat.mem_primeFactors.mpr ⟨pp, hpn, hn⟩
    have ep := simple_exp hn pp hpn (hs p pp (by omega) (by omega) (by omega) hl)
    rcases hd with dv | dv | dv
    · exact ne (single_source h (by norm_num) (by decide) ss7 mem m41
        (by rwa [ep, pow_one]) d7)
    · have eq := single_source h (by norm_num) (by decide) ss41 mem m3
        (by rwa [ep, pow_one]) d41
      omega
    · exact no13 ((cop2 (by norm_num : Nat.Prime 13) (by decide)).dvd_of_dvd_mul_left
        (dvd_two_mul_of_src h mem (by rwa [ep, pow_one])))
  have no97 := block 97 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have no193 : ¬ 193 ∣ n := by
    intro hd
    have pp : Nat.Prime 193 := by norm_num
    have ep := simple_exp hn pp hd (hs 193 pp (by decide) (by decide) (by decide) (by decide))
    exact no97 ((cop2 (by norm_num : Nat.Prime 97) (by decide)).dvd_of_dvd_mul_left
      (dvd_two_mul_of_src h (Nat.mem_primeFactors.mpr ⟨pp, hd, hn⟩) (by rw [ep]; decide)))
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact no13 | exact no193 | (apply block <;> norm_num)

section
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.lean#L270-L294 (via LTS Wiki)
theorem denominator_gap (S : Finset ℕ) (d : ℕ→ℕ) (pos : ∀p∈S,0<d p)
    (small : (∏p∈S,(1+1/(d p:ℚ))) < 2) :
    1 ≤ ((∏p∈S,d p):ℕ)*(2-∏p∈S,(1+1/(d p:ℚ))) := by
  let P := ∏p∈S,d p
  let Q := ∏p∈S,(d p+1)
  let y := ∏p∈S,(1+1/(d p:ℚ))
  have ppos : 0<P := prod_pos pos
  have pposQ : (0:ℚ)<P := by exact_mod_cast ppos
  have ratio : y=(Q:ℚ)/P := by
    dsimp [y,Q,P]
    push_cast
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have q : (d p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  change y<2 at small
  rw [ratio] at small
  have gap : Q+1 ≤ 2*P := by
    have lt : Q<2*P := by exact_mod_cast (div_lt_iff₀ pposQ).mp small
    omega
  have g : (Q:ℚ)+1 ≤ 2*P := by exact_mod_cast gap
  have equal := (eq_div_iff pposQ.ne').mp ratio
  change 1 ≤ (P:ℚ)*(2-y)
  nlinarith only [g,equal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.lean#L296-L314 (via LTS Wiki)
theorem gap_constants (k : ℕ) :
    let B := 4^(k+1).factorial
    let C := 4^(k+2).factorial
    2*B ≤ C ∧ (4*B)^(k+1) ≤ C := by
  intro B C
  have fpos := Nat.factorial_pos (k+1)
  have kf := Nat.self_le_factorial (k+1)
  have a : (k+1).factorial+1 ≤ (k+2).factorial := by
    rw [Nat.factorial_succ (k+1)]
    nlinarith
  have b : ((k+1).factorial+1)*(k+1) ≤ (k+2).factorial := by
    rw [Nat.factorial_succ (k+1)]
    nlinarith
  have first := Nat.pow_le_pow_right (by decide : 0<4) a
  rw [pow_succ] at first
  change 2*4^(k+1).factorial ≤ 4^(k+2).factorial ∧ (4*4^(k+1).factorial)^(k+1) ≤ 4^(k+2).factorial
  refine ⟨by omega,?_⟩
  rw [mul_comm 4,←pow_succ,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.lean#L317-L369 (via LTS Wiki)
theorem few_factors_gap (k : ℕ) (S : Finset ℕ) (size : S.card ≤ k) (d : ℕ→ℕ)
    (pos : ∀p∈S,0<d p) (small : (∏p∈S,(1+1/(d p:ℚ))) < 2) :
    1 ≤ (4:ℚ)^(k+1).factorial*(2-∏p∈S,(1+1/(d p:ℚ))) := by
  induction k generalizing S with
  | zero =>
    have empty : S=∅ := card_eq_zero.mp (by omega)
    norm_num [empty]
  | succ k ih =>
    let B := 4^(k+1).factorial
    let C := 4^(k+2).factorial
    have bpos : 0<B := pow_pos (by decide) _
    obtain ⟨step,power⟩ := gap_constants k
    change 2*B ≤ C at step
    change (4*B)^(k+1) ≤ C at power
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp,largest⟩ := exists_max_image S d ne
      let Y := ∏q∈S.erase p,(1+1/(d q:ℚ))
      let X := ∏q∈S,(1+1/(d q:ℚ))
      have eq : X=(1+1/(d p:ℚ))*Y := (mul_prod_erase _ _ hp).symm
      change X < 2 at small
      have Ypos : 0 ≤ Y := prod_nonneg (fun _ _ => by positivity)
      have de : (0:ℚ)<d p := by exact_mod_cast pos p hp
      have yx : Y ≤ X := by rw [eq]; exact le_mul_of_one_le_left Ypos (by simp)
      have ysmall : Y<2 := lt_of_le_of_lt yx small
      have old := ih (S.erase p) (by rw [card_erase_of_mem hp]; omega)
        (fun q hq => pos q (mem_of_mem_erase hq)) ysmall
      change 1 ≤ (4:ℚ)^(k+1).factorial*(2-Y) at old
      have oldQ : 1 ≤ (B:ℚ)*(2-Y) := by simpa [B] using old
      have target : 1 ≤ (C:ℚ)*(2-X) := by
        by_cases large : 4*B ≤ d p
        · have boundary : 4*(B:ℚ) ≤ d p := by exact_mod_cast large
          have fourB : (0:ℚ) ≤ 2*B := by positivity
          have loss : (2*(B:ℚ)*Y)/(d p) ≤ 1 := by
            apply (div_le_one de).2
            nlinarith only [boundary,mul_le_mul_of_nonneg_left ysmall.le fourB]
          have loss' : 2*(B:ℚ)*(X-Y) ≤ 1 := by
            rw [eq]
            convert loss using 1
            ring
          have intermediate : 1 ≤ (2*(B:ℚ))*(2-X) := by nlinarith only [oldQ,loss']
          exact intermediate.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast step) (sub_nonneg.mpr small.le))
        · have all : ∀q∈S,d q ≤ 4*B := fun q hq => (largest q hq).trans (le_of_not_ge large)
          have limit : (∏q∈S,d q) ≤ C := calc
            _ ≤ ∏_q∈S,4*B := prod_le_prod' all
            _ = (4*B)^S.card := by simp
            _ ≤ (4*B)^(k+1) := Nat.pow_le_pow_right (by positivity) size
            _ ≤ C := power
          have raw := denominator_gap S d pos small
          exact raw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast limit) (sub_nonneg.mpr small.le))
      simpa [C,X] using target
    · have empty := not_nonempty_iff_eq_empty.mp ne
      rw [empty,prod_empty,show (2:ℚ)-1=1 by norm_num,mul_one]
      exact one_le_pow₀ (by norm_num)

end

-- At most r / B exact prime powers can be in (r, B*r] once
-- log r is large enough. Each contributes more than log r to psi.
theorem middle_count {V : Finset ℕ} {e : ℕ → ℕ} {r B : ℕ} (hr : 0 < r) (hb : 0 < B)
    (hbig : (Real.log 4 + 4) * (B : ℝ)^2 < Real.log r)
    (hV : ∀ p ∈ V, p.Prime ∧ r < p ^ e p ∧ p ^ e p ≤ B * r) :
    B * V.card ≤ r := by
  have sub : V ⊆ Nat.primesLE (B * r) := by
    intro p hp
    obtain ⟨pp, hl, hh⟩ := hV p hp
    have ep : e p ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at hl
      omega
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow ep _).trans hh, pp⟩
  have est : (V.card : ℝ) * Real.log r ≤ Chebyshev.psi (B * r : ℕ) := by
    rw [Chebyshev.psi_eq_sum_mul_log_prime, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · intro p hp
      obtain ⟨pp, hl, hh⟩ := hV p hp
      have hl' : (r : ℝ) ≤ (p : ℝ)^e p := by exact_mod_cast hl.le
      have hi := Real.log_le_log (by positivity) hl'
      rw [Real.log_pow] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_log_of_pow_le pp.one_lt hh)
        (Real.log_nonneg (by exact_mod_cast pp.one_lt.le)))
    · intro p hp _
      exact mul_nonneg (by positivity)
        (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
  have top := est.trans (Chebyshev.psi_le_const_mul_self (by positivity))
  push_cast at top
  have lp : 0 < Real.log r := lt_of_le_of_lt (by positivity) hbig
  have step : (B : ℝ) * V.card ≤ r := by
    apply le_of_mul_le_mul_right _ lp
    nlinarith only [mul_le_mul_of_nonneg_left top (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_right hbig.le (Nat.cast_nonneg (α := ℝ) r)]
  exact_mod_cast step

theorem tail_reciprocals {V : Finset ℕ} {e : ℕ → ℕ} {r B : ℕ}
    (hr : 0 < r) (hb : 0 < B) (hbig : (Real.log 4 + 4) * (B : ℝ)^2 < Real.log r)
    (hcard : V.card ≤ r) (hv : ∀ p ∈ V, p.Prime ∧ r < p ^ e p) :
    (B : ℚ) * (∑ p ∈ V, 1 / (↑(p ^ e p) : ℚ)) ≤ 2 := by
  let W := V.filter (fun p => p ^ e p ≤ B * r)
  let Y := V.filter (fun p => ¬ p ^ e p ≤ B * r)
  let f := fun p : ℕ => 1 / (↑(p ^ e p) : ℚ)
  have sw : W ⊆ V := Finset.filter_subset _ _
  have mid := middle_count (V := W) (e := e) hr hb hbig (by
    intro p hp
    exact ⟨(hv p (sw hp)).1, (hv p (sw hp)).2, (Finset.mem_filter.mp hp).2⟩)
  have hw : (B : ℚ) * ∑ p ∈ W, f p ≤ 1 := by
    have est := Finset.sum_le_card_nsmul W f (1 / (r : ℚ)) (fun p hp =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hv p (sw hp)).2.le))
    rw [nsmul_eq_mul] at est
    refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ (B : ℚ))).trans ?_
    field_simp
    exact_mod_cast mid
  have hy : (B : ℚ) * ∑ p ∈ Y, f p ≤ 1 := by
    have est := Finset.sum_le_card_nsmul Y f (1 / ((B : ℚ) * r)) (fun p hp =>
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (le_of_not_ge (Finset.mem_filter.mp hp).2)))
    rw [nsmul_eq_mul] at est
    refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ (B : ℚ))).trans ?_
    field_simp
    exact_mod_cast (Finset.card_le_card (show Y ⊆ V from Finset.filter_subset _ _)).trans hcard
  change (B : ℚ) * ∑ p ∈ V, f p ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not V (fun p => p ^ e p ≤ B * r), mul_add]
  exact (add_le_add hw hy).trans (by norm_num)

-- It suffices to bound the number of components at most the number
-- of prime factors. No restrictions on the larger components are needed.
theorem few_small_components (k : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 25 ≤ padicValNat 2 n →
      (n.primeFactors.filter (fun p => p ^ n.factorization p ≤ n.primeFactors.card)).card ≤ k →
      padicValNat 2 n ≤ A := by
  let D : ℕ := 4 ^ (k + 1).factorial
  let B : ℕ := 8 * D
  have hd : 0 < D := by unfold D; positivity
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((Real.log 4 + 4) * (B : ℝ)^2))
  have fin := (Set.finite_le_nat N).biUnion fun i _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors i
  obtain ⟨A, hA⟩ := (fin.image (fun n => padicValNat 2 n)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hk
  let r := n.primeFactors.card
  let d := fun p : ℕ => p ^ n.factorization p
  let f := fun p : ℕ => 1 + 1 / (d p : ℚ)
  let U := n.primeFactors.filter (fun p => d p ≤ r)
  let V := n.primeFactors.filter (fun p => ¬ d p ≤ r)
  have su : U ⊆ n.primeFactors := Finset.filter_subset _ _
  have sv : V ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpos : ∀ p ∈ n.primeFactors, 0 < d p := fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hgt : ∀ p ∈ n.primeFactors, 1 < f p := by
    intro p hp
    have := hpos p hp
    unfold f
    exact lt_add_of_pos_right _ (by positivity)
  have total : ∏ p ∈ n.primeFactors, f p = 2 := by
    simpa only [f, d, Nat.cast_pow] using abundance_eq_two hn
  have eqprod : (∏ p ∈ U, f p) * ∏ p ∈ V, f p = 2 :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => d p ≤ r) f).trans total
  have two : 2 ∈ V := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩, ?_⟩
    unfold d r
    rw [fact2_eq]
    have le := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
    obtain ⟨j, hj⟩ : ∃ j, padicValNat 2 n = j + 2 := ⟨padicValNat 2 n - 2, by omega⟩
    rw [hj, pow_add]
    have ht := Nat.lt_two_pow_self (n := j)
    have h1 : 0 < j := by omega
    omega
  have large : 1 < ∏ p ∈ V, f p := by
    have eq : ∏ _p ∈ V, (1 : ℚ) = 1 := by simp
    rw [← eq]
    exact Finset.prod_lt_prod_of_nonempty (fun _ _ => zero_lt_one) (fun p hp => hgt p (sv hp))
      ⟨2, two⟩
  have pos : 0 < ∏ p ∈ U, f p := Finset.prod_pos fun p hp => zero_lt_one.trans (hgt p (su hp))
  have small : ∏ p ∈ U, f p < 2 := by nlinarith [mul_lt_mul_of_pos_left large pos]
  have gap : 1 ≤ (D : ℚ) * (2 - ∏ p ∈ U, f p) := by
    have step := few_factors_gap k U hk d (fun p hp => hpos p (su hp)) small
    simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using step
  have rle : r ≤ N := by
    by_contra! hnr
    have hr : 0 < r := by omega
    have big : (Real.log 4 + 4) * (B : ℝ)^2 < Real.log r :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (hN.trans (by exact_mod_cast hnr))
    have tail := tail_reciprocals (V := V) (e := n.factorization) hr hb big
      (Finset.card_le_card sv) (fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (sv hp), lt_of_not_ge (Finset.mem_filter.mp hp).2⟩)
    let t := ∑ p ∈ V, 1 / (d p : ℚ)
    have cost : (1 - t) * (∏ p ∈ V, f p) ≤ 1 := by
      refine product_cost V f (fun p => 1 / (d p : ℚ)) ?_ (fun _ _ => by positivity)
      intro p hp
      refine ⟨(hgt p (sv hp)).le, ?_⟩
      unfold f
      nlinarith [sq_nonneg (1 / (d p : ℚ))]
    have diff : 2 - (∏ p ∈ U, f p) ≤ 2 * t := by
      have hh := mul_le_mul_of_nonneg_left cost pos.le
      rw [← mul_assoc, mul_comm _ (1 - t), mul_assoc, eqprod] at hh
      linarith
    change (↑(8 * D : ℕ) : ℚ) * t ≤ 2 at tail
    push_cast at tail
    linarith [mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg (α := ℚ) D)]
  exact hA (Set.mem_image_of_mem _ (Set.mem_iUnion₂.mpr ⟨r, rle, hn, rfl⟩))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  obtain ⟨C, hc⟩ := few_small_components (max A B)
  refine ⟨C, ?_⟩
  intro n hn _hfree hmax S hS hcard h3 hres t5 t7 hu h41 hodd htwo hfour hsrc h5
  obtain ⟨u, ou, eu, cu, u3, u5, u7⟩ := hu
  have e3 : 4 ≤ n.factorization 3 := by omega
  have e5 : 2 ≤ n.factorization 5 :=
    ((show Nat.Prime 5 by norm_num).pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 5).mp h5).2.2
  have lo := lower_bound hn e3 e5 h41
  apply hc n hn lo
  rcases lt_or_ge (1/200 : ℚ) (∑ p ∈ (S.erase 3).erase 5, 1 / (p : ℚ)) with big | small
  · exact (hA n hn hmax S hS hcard h3 hres t5 t7
      ⟨u, ou, eu, cu, u3, u5, u7⟩ h41 hodd htwo hfour hsrc h5 lo big).trans (le_max_left _ _)
  have ul : 11 ≤ u := by
    rcases cu with h1 | h11
    · have hsmall := sparse_four hn hS h3 h5 (by omega) small
      omega
    · exact h11
  obtain ⟨u41, no52, no53, no2, avoid⟩ := sieve hn
    (Nat.dvd_of_factorization_pos (by omega)) (Nat.dvd_of_factorization_pos (by omega))
    h41 ou eu (by
      intro p pp h2 h3' h5' hl hd
      exact small_out small pp.pos hl (Finset.mem_erase.mpr
        ⟨h5', Finset.mem_erase.mpr ⟨h3', (hS p).mpr ⟨pp, h2, hd⟩⟩⟩))
  exact (hB n hn hmax S hS hcard h3 hres t5 t7
    h41 hodd htwo hfour hsrc h5 lo small
    ⟨u, ou, eu, ul, u3, u5, u7, u41⟩ (by omega) no52 no53 no2 avoid).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41_H4_R1
