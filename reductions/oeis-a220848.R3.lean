import OMAStatements.S_oeis_a220848

-- Reduction oeis-a220848.R3 of A220848: a(n) = sum(d|n) product(dx|n, dx<=d) d_x.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, unconditionally:
--  * `1 ≤ n → n ≤ a n` (the term d = n of the sum is the product of all divisors, which is ≥ n).
--  * `small`: there is no collision `a m = a n` with `m ≤ 10` and any `n`
--    (because then `n ≤ a n = a m ≤ 113`, and the finite table is checked by `decide`).
--  * `prime_case`: no collision with `m < n` and `m` prime. Indeed `a p = p + 1` for a prime `p`,
--    while `a n ≥ 2 n` for composite `n ≥ 2`; so `a m = a n` forces `n` prime too, then `m = n`.
-- The residual is a collision with the smaller index composite, `> 10`. H1 covers prime powers,
-- H2 everything else.

namespace OMA.R_oeis_a220848_R3

open OMA.S_oeis_a220848

/-- The term `d = n` of the defining sum is the product of all divisors of `n`, hence `a n ≥ n`. -/
lemma an_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ a n := by
  have hn0 : n ≠ 0 := by omega
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn0
  have hsum : (∏ e ∈ n.divisors.filter (· ≤ n), e) ≤ a n := by
    rw [a]
    exact Finset.single_le_sum (f := fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e)
      (fun i hi => Nat.zero_le _) hmem
  have hfil : n.divisors.filter (· ≤ n) = n.divisors := by
    refine Finset.filter_true_of_mem ?_
    intro x hx
    exact Nat.divisor_le hx
  rw [hfil] at hsum
  have hprod : n ≤ ∏ e ∈ n.divisors, e := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun x : ℕ => x)
      (s := {n}) (t := n.divisors) (by simp [hmem]) (fun i hi => Nat.zero_le i)
      (fun i hi _ => Nat.one_le_iff_ne_zero.mpr (Nat.pos_of_mem_divisors hi).ne')
    simpa using h
  exact le_trans hprod hsum

lemma hval : ∀ m ∈ Finset.Icc 1 10, a m ≤ 113 := by
  decide +kernel

lemma hfin : ∀ m ∈ Finset.Icc 1 10, ∀ n ∈ Finset.Icc 1 113, a m = a n → m = n := by
  decide +kernel

/-- No collision with the smaller index at most `10`. -/
lemma small : ∀ m n : ℕ, 1 ≤ m → m ≤ 10 → 1 ≤ n → a m = a n → m = n := by
  intro m n hm1 hm10 hn1 he
  have hnle : n ≤ 113 := by
    have h1 := an_ge n hn1
    rw [← he] at h1
    exact le_trans h1 (hval m (by simp [hm1, hm10]))
  exact hfin m (by simp [hm1, hm10]) n (by simp [hn1, hnle]) he

lemma divisors_prime (p : ℕ) (hp : p.Prime) : p.divisors = {1, p} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, -⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, hp.ne_zero⟩
    · exact ⟨dvd_rfl, hp.ne_zero⟩

lemma a_prime (p : ℕ) (hp : p.Prime) : a p = p + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1p : (1 : ℕ) ≠ p := by omega
  rw [a, divisors_prime p hp, Finset.sum_pair h1p]
  have hfil1 : ({1, p} : Finset ℕ).filter (· ≤ 1) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx1⟩
      rcases hx with h | h
      · exact h
      · omega
    · intro hx
      exact ⟨Or.inl hx, by omega⟩
  have hfilp : ({1, p} : Finset ℕ).filter (· ≤ p) = {1, p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, -⟩
      exact hx
    · intro hx
      refine ⟨hx, ?_⟩
      rcases hx with h | h
      · omega
      · omega
  rw [hfil1, hfilp, Finset.prod_singleton, Finset.prod_pair h1p]
  omega

/-- A composite `n ≥ 2` has `a n ≥ 2 n`: the smallest prime factor `d` and `n` are two distinct
divisors, so the product of all divisors is at least `2 n`, and it is one of the summands. -/
lemma a_comp_ge (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) : 2 * n ≤ a n := by
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  set d := n.minFac with hd
  have hdprime : d.Prime := Nat.minFac_prime hn1
  have hddvd : d ∣ n := Nat.minFac_dvd n
  have hdne : d ≠ n := by
    intro h
    exact hnp (h ▸ hdprime)
  have hdmem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hddvd, hn0⟩
  have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n hn0
  have hsubset : ({d, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [hdmem, hnmem]
  have hle_prod : (∏ e ∈ ({d, n} : Finset ℕ), e) ≤ ∏ e ∈ n.divisors, e :=
    Finset.prod_le_prod_of_subset_of_one_le (f := fun x : ℕ => x) hsubset
      (fun i hi => Nat.zero_le i)
      (fun i hi _ => Nat.one_le_iff_ne_zero.mpr (Nat.pos_of_mem_divisors hi).ne')
  have hpair : (∏ e ∈ ({d, n} : Finset ℕ), e) = d * n := by
    rw [Finset.prod_pair hdne]
  have hsum : (∏ e ∈ n.divisors.filter (· ≤ n), e) ≤ a n := by
    rw [a]
    exact Finset.single_le_sum (f := fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e)
      (fun i hi => Nat.zero_le _) hnmem
  have hfil : n.divisors.filter (· ≤ n) = n.divisors := by
    refine Finset.filter_true_of_mem ?_
    intro x hx
    exact Nat.divisor_le hx
  rw [hfil] at hsum
  have hd2 : 2 ≤ d := hdprime.two_le
  calc 2 * n ≤ d * n := Nat.mul_le_mul_right n hd2
    _ = ∏ e ∈ ({d, n} : Finset ℕ), e := hpair.symm
    _ ≤ ∏ e ∈ n.divisors, e := hle_prod
    _ ≤ a n := hsum

/-- No collision with the smaller index prime. -/
lemma prime_case : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m < n → m.Prime → a m ≠ a n := by
  intro m n hm1 hn1 hmn hmp he
  have hn2 : 2 ≤ n := by have := hmp.two_le; omega
  rw [a_prime m hmp] at he
  by_cases hnp : n.Prime
  · rw [a_prime n hnp] at he
    omega
  · have hge := a_comp_ge n hn2 hnp
    omega

/-- Residual case 1: the smaller index is a genuine prime power (composite, exponent at least 2). -/
def H1 : Prop :=
  ∀ m n : ℕ, 10 < m → m < n → ¬ m.Prime →
    (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k) → a m ≠ a n

/-- Residual case 2: the smaller index is composite but not a prime power (at least two distinct
prime factors). -/
def H2 : Prop :=
  ∀ m n : ℕ, 10 < m → m < n → ¬ m.Prime →
    ¬ (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k) → a m ≠ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220848.main := by
  intro h1 h2 m n hm1 hn1 he
  rcases lt_trichotomy m n with hlt | heq | hgt
  · by_cases hm10 : m ≤ 10
    · exact small m n hm1 hm10 hn1 he
    · have hm11 : 10 < m := by omega
      by_cases hmp : m.Prime
      · exact absurd he (prime_case m n hm1 hn1 hlt hmp)
      · by_cases hpw : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k
        · exact absurd he (h1 m n hm11 hlt hmp hpw)
        · exact absurd he (h2 m n hm11 hlt hmp hpw)
  · exact heq
  · by_cases hn10 : n ≤ 10
    · exact (small n m hn1 hn10 hm1 he.symm).symm
    · have hn11 : 10 < n := by omega
      by_cases hnp : n.Prime
      · exact absurd he.symm (prime_case n m hn1 hm1 hgt hnp)
      · by_cases hpw : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k
        · exact absurd he.symm (h1 n m hn11 hgt hnp hpw)
        · exact absurd he.symm (h2 n m hn11 hgt hnp hpw)

end OMA.R_oeis_a220848_R3
