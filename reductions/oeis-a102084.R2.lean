import OMAStatements.S_oeis_a102084

-- Credit: @Ethant35
/-!
# A weighted sieve and shifted Liouville sums for binary Goldbach

For N = 2n let P be the product of the primes up to the fifth root of N.
S consists of primes p in [2,N−2] for which N−p is coprime to P.

H1 concerns counts in progressions to prime-power moduli within S.
H2 concerns the Liouville function on complementary quotients in
progressions over all primes in [2,N−2], without a sifting condition.

The two estimates are conjectural. We prove a quantitative transference
inequality for arbitrary finite sets and arbitrary squarefree P. With the
stated constants, more than one sixteenth of S yields prime complements.
All smaller even N are handled by a finite certificate in the kernel.
-/

namespace OMA.R_oeis_a102084_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The mean charge for prime powers dividing a sifted complement is
strictly below three eighths of log N. Only primes below sqrt N contribute. -/
def H1 : Prop :=
  ∀ n : ℕ, 1563 ≤ n →
    let N := 2 * n
    let P := primorial (Nat.findGreatest (fun t => t ^ 5 ≤ N) N)
    let A := (Icc 2 (N - 2)).filter Nat.Prime
    let S := A.filter fun p => P.Coprime (N - p)
    8 * (∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
      ∑ a ∈ Icc 1 (Nat.log q N), ((S.filter fun p => q ^ a ∣ N - p).card : ℝ)) <
        3 * Real.log N * S.card

/-- A one-sided mean estimate for shifted Liouville sums. Each quotient
has coefficient +8, while the comparison term only counts primes in the
residue class N modulo d with the usual inclusion-exclusion coefficient. -/
def H2 : Prop :=
  ∀ n : ℕ, 1563 ≤ n →
    let N := 2 * n
    let P := primorial (Nat.findGreatest (fun t => t ^ 5 ≤ N) N)
    let A := (Icc 2 (N - 2)).filter Nat.Prime
    (∑ d ∈ P.divisors, ∑ p ∈ A with d ∣ N - p,
      (8 * (-1 : ℝ) ^ Ω ((N - p) / d) - (μ d : ℝ))) ≤ 0

/-- Exact inclusion-exclusion for one complementary quotient. Multiplying
the Liouville signs of m and of its squarefree divisor d cancels d. -/
theorem quotient_sign {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m) (hs : Squarefree d) :
    (-1 : ℝ) ^ Ω (m / d) = (-1 : ℝ) ^ Ω m * (μ d : ℝ) := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  have hq : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (by omega) hd⟩
  have hc : Ω m = Ω (m / d) + Ω d := by
    simpa only [Nat.div_mul_cancel hd] using cardFactors_mul hq hd0
  rw [moebius_apply_of_squarefree hs, hc, pow_add]
  push_cast
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

theorem divisor_twist {P m : ℕ} (hs : Squarefree P) (hm : m ≠ 0) :
    (∑ d ∈ P.divisors with d ∣ m, (8 * (-1 : ℝ) ^ Ω (m / d) - (μ d : ℝ))) =
      if P.Coprime m then 8 * (-1 : ℝ) ^ Ω m - 1 else 0 := by
  have hp : P ≠ 0 := hs.ne_zero
  have hg : P.gcd m ≠ 0 := Nat.gcd_ne_zero_left hp
  have hds : P.divisors.filter (fun d => d ∣ m) = (P.gcd m).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hp, hg, ne_eq,
      not_false_eq_true, and_true]
  have hmu : (∑ d ∈ (P.gcd m).divisors, μ d) = if P.gcd m = 1 then 1 else 0 := by
    rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]
  rw [hds]
  have he : ∀ d ∈ (P.gcd m).divisors,
      8 * (-1 : ℝ) ^ Ω (m / d) - (μ d : ℝ) =
        (8 * (-1 : ℝ) ^ Ω m - 1) * (μ d : ℝ) := by
    intro d hd
    obtain ⟨hP, hdm⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
    rw [quotient_sign hm hdm (Squarefree.squarefree_of_dvd hP hs)]
    ring
  rw [sum_congr rfl he, ← mul_sum, ← Int.cast_sum, hmu]
  simp only [Nat.coprime_iff_gcd_eq_one]
  split <;> simp

/-- A sum of progression sums without a sieve condition is exactly the
signed excess on the sifted set. This also handles the case P = 1. -/
theorem twist_sum {P N : ℕ} (hs : Squarefree P) (A : Finset ℕ)
    (ha : ∀ p ∈ A, p < N) :
    (∑ d ∈ P.divisors, ∑ p ∈ A with d ∣ N - p,
      (8 * (-1 : ℝ) ^ Ω ((N - p) / d) - (μ d : ℝ))) =
    ∑ p ∈ A with P.Coprime (N - p), (8 * (-1 : ℝ) ^ Ω (N - p) - 1) := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simpa only [sum_filter] using divisor_twist hs (Nat.sub_ne_zero_of_lt (ha p hp))

/-- The logarithms of the prime factors, taken with multiplicity, add to log m. -/
theorem log_factors {m : ℕ} (hm : m ≠ 0) :
    (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log q) = Real.log m := by
  have h : (∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q) = m := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
  calc
    _ = ∑ q ∈ m.primeFactors, Real.log ((q : ℝ) ^ m.factorization q) := by
        simp only [Real.log_pow]
    _ = Real.log (∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q) := by
        refine (Real.log_prod fun q hq => pow_ne_zero _ ?_).symm
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ = _ := congrArg Real.log h

/-- A positive-part Richert charge. Its lower bound uses all prime factors,
including repeated ones. The sign of the unsifted logarithm is essential. -/
theorem charge_floor {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (Ω m : ℝ) * Real.log N - 2 * Real.log m ≤
      ∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
  have hc : (Ω m : ℝ) = ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Nat.cast_sum]
  have hsub : m.primeFactors ⊆ N.primesLE := fun q hq =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hq).trans hmN,
      Nat.prime_of_mem_primeFactors hq⟩
  calc
    _ = ∑ q ∈ m.primeFactors,
        (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
      rw [hc, ← log_factors hm.ne', sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ m.primeFactors,
        max 0 (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
      exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (by positivity)

/-- An odd number of prime factors forces either a prime or at least
three prime factors. In the latter case the charge is at least log N. -/
theorem sign_charge {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) :
    (1 - (-1 : ℝ) ^ Ω m) * Real.log N ≤
      2 * (∑ q ∈ N.primesLE,
        max 0 (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ)) +
      2 * Real.log N * (if m.Prime then 1 else 0) := by
  have hN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpos : 0 ≤ ∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
      (m.factorization q : ℝ) :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (by positivity)
  rcases neg_one_pow_eq_or ℝ (Ω m) with h | h
  · rw [h]; split <;> linarith
  rw [h]
  split
  · linarith
  next hnp =>
    have hz : Ω m ≠ 0 := fun he => by
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp he with h0 | h1 <;> omega
    have ho : Ω m ≠ 1 := fun he => hnp (cardFactors_eq_one_iff_prime.mp he)
    have ht : Ω m ≠ 2 := fun he => by norm_num [he] at h
    have h3 : (3 : ℝ) ≤ Ω m := by exact_mod_cast (show 3 ≤ Ω m by omega)
    have hle : Real.log m ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmN)
    linarith [charge_floor (show 0 < m by omega) hmN, mul_le_mul_of_nonneg_right h3 hN]

/-- Counting divisibility by successive powers recovers the full valuation. -/
theorem power_count {N m q : ℕ} (hm : 0 < m) (hmN : m ≤ N) (hq : q.Prime) :
    (∑ a ∈ Icc 1 (Nat.log q N), (if q ^ a ∣ m then (1 : ℝ) else 0)) =
      (m.factorization q : ℝ) := by
  have hv : m.factorization q ≤ Nat.log q N :=
    Nat.le_log_of_pow_le hq.one_lt ((Nat.le_of_dvd hm (Nat.ordProj_dvd m q)).trans hmN)
  have hset : (Icc 1 (Nat.log q N)).filter (fun a => q ^ a ∣ m) =
      Icc 1 (m.factorization q) := by
    ext a
    simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [sum_boole, hset, Nat.card_Icc]
  simp

/-- Count the same incidences first by the modulus q^a, then by p. -/
theorem count_by_modulus {N : ℕ} (S : Finset ℕ) (hs : ∀ p ∈ S, p < N) :
    (∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
      ∑ a ∈ Icc 1 (Nat.log q N), ((S.filter fun p => q ^ a ∣ N - p).card : ℝ)) =
    ∑ p ∈ S, ∑ q ∈ N.primesLE,
      max 0 (Real.log N - 2 * Real.log q) * ((N - p).factorization q : ℝ) := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [← mul_sum]
  congr 1
  simp only [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  exact power_count (Nat.sub_pos_of_lt (hs p hp)) (Nat.sub_le _ _) (Nat.mem_primesLE.mp hq).2

/-- The pointwise estimate summed over any finite set of shifts. -/
theorem charge_sum {N : ℕ} (S : Finset ℕ) (hs : ∀ p ∈ S, p + 2 ≤ N) :
    ((S.card : ℝ) - ∑ p ∈ S, (-1 : ℝ) ^ Ω (N - p)) * Real.log N ≤
      2 * (∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
        ∑ a ∈ Icc 1 (Nat.log q N), ((S.filter fun p => q ^ a ∣ N - p).card : ℝ)) +
      2 * Real.log N * (S.filter fun p => (N - p).Prime).card := by
  have h := sum_le_sum (s := S) fun p hp =>
    sign_charge (m := N - p) (by have := hs p hp; omega) (Nat.sub_le _ _)
  rw [count_by_modulus S (fun p hp => by have := hs p hp; omega)]
  simpa only [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_add_distrib,
    ← mul_sum, sum_boole] using h

/-- No primality assumption on the elements of A is required for this
implication. A strict weighted bound also forces S to be nonempty. -/
theorem transfer {P N : ℕ} (hsq : Squarefree P) (hN : 2 ≤ N) (A : Finset ℕ)
    (ha : ∀ p ∈ A, p + 2 ≤ N) :
    let S := A.filter fun p => P.Coprime (N - p)
    8 * (∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
      ∑ a ∈ Icc 1 (Nat.log q N), ((S.filter fun p => q ^ a ∣ N - p).card : ℝ)) <
        3 * Real.log N * S.card →
    (∑ d ∈ P.divisors, ∑ p ∈ A with d ∣ N - p,
      (8 * (-1 : ℝ) ^ Ω ((N - p) / d) - (μ d : ℝ))) ≤ 0 →
    S.card < 16 * (S.filter fun p => (N - p).Prime).card := by
  intro S hw ht
  rw [twist_sum hsq A (fun p hp => by have := ha p hp; omega)] at ht
  change (∑ p ∈ S, (8 * (-1 : ℝ) ^ Ω (N - p) - 1)) ≤ 0 at ht
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at ht
  have hh := charge_sum S (fun p hp => ha p (mem_filter.mp hp).1)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsign := mul_nonpos_of_nonpos_of_nonneg ht hl.le
  have hc : (S.card : ℝ) * Real.log N <
      16 * ((S.filter fun p => (N - p).Prime).card : ℝ) * Real.log N := by
    linarith only [hw, hh, hsign]
  exact_mod_cast (mul_lt_mul_iff_left₀ hl).mp hc

-- The following criterion adapts the converse direction of the following lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-509519.R1.H1.lean#L11-L23 (via LTS Wiki)
/-- The prime check needs only one gcd. A composite has a factor no
larger than its square root. -/
theorem prime_by_gcd {d q : ℕ} (hq : 2 ≤ q) (hbound : q < (d + 1) ^ 2)
    (hg : Nat.gcd q d.factorial = 1) : q.Prime := by
  by_contra hn
  have hs : q.minFac ≤ d := by
    by_contra! h
    exact (not_le_of_gt hbound)
      ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  have hd : q.minFac ∣ Nat.gcd q d.factorial :=
    Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (Nat.minFac_pos q) hs)
  rw [hg] at hd
  exact (Nat.minFac_prime (by omega : q ≠ 1)).ne_one (Nat.dvd_one.mp hd)


/-- Screening with the factorial gcd is enough for q above the trial bound.
For q below the bound the small direct primality test is used. -/
theorem finite_search {n a b : ℕ} (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hs : (List.range' a b).all (fun j => ps.any fun p =>
      let q := 2 * j - p
      2 ≤ q && (if q ≤ 55 then decide q.Prime else Nat.gcd q (55).factorial == 1)) = true)
    (hl : a ≤ n) (hu : n < a + b) (hh : n < 1563) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n = p + q := by
  have hn : n ∈ List.range' a b :=
    List.mem_range'.mpr ⟨n - a, by omega, by omega⟩
  obtain ⟨p, hpm, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs n hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨p, 2 * n - p, hp p hpm, ?_, by omega⟩
  by_cases h : 2 * n - p ≤ 55
  · simpa only [if_pos h, decide_eq_true_eq] using hc.2
  · apply prime_by_gcd (d := 55) hc.1 (by norm_num; omega)
    simpa only [if_neg h, beq_iff_eq] using hc.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Direct verification up to and including the last even integer below 5^5. -/
theorem small (n : ℕ) (hl : 2 ≤ n) (hh : n < 1563) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n = p + q := by
  let ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73, 103]
  have hp : ∀ p ∈ ps, p.Prime := by
    intro p h
    have hc : ps.all (fun t => decide t.Prime) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hc p h)
  by_cases h1 : n < 402
  · exact finite_search (a := 2) (b := 400) ps hp (by decide +kernel) hl h1 hh
  by_cases h2 : n < 802
  · exact finite_search (a := 402) (b := 400) ps hp (by decide +kernel) (by omega) h2 hh
  by_cases h3 : n < 1202
  · exact finite_search (a := 802) (b := 400) ps hp (by decide +kernel) (by omega) h3 hh
  exact finite_search (a := 1202) (b := 361) ps hp (by decide +kernel) (by omega) hh hh

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102084.main := by
  intro hw ht n hn
  by_cases hsmall : n < 1563
  · exact small n hn hsmall
  let N := 2 * n
  let z := Nat.findGreatest (fun t => t ^ 5 ≤ N) N
  let A := (Icc 2 (N - 2)).filter Nat.Prime
  let S := A.filter fun p => (primorial z).Coprime (N - p)
  have hN : 2 ≤ N := by unfold N; omega
  have ha : ∀ p ∈ A, p + 2 ≤ N := by
    intro p hp
    have h := (mem_Icc.mp (mem_filter.mp hp).1).2
    omega
  have hd : S.card < 16 * (S.filter fun p => (N - p).Prime).card :=
    transfer (squarefree_primorial z) hN A ha (hw n (by omega)) (ht n (by omega))
  have hc : 0 < (S.filter fun p => (N - p).Prime).card := by omega
  obtain ⟨p, hp⟩ := card_pos.mp hc
  obtain ⟨hpS, hq⟩ := mem_filter.mp hp
  have hpA := (mem_filter.mp hpS).1
  have hle := ha p hpA
  exact ⟨p, N - p, (mem_filter.mp hpA).2, hq, by change N = p + (N - p); omega⟩

end OMA.R_oeis_a102084_R2
