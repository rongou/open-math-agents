import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1

-- Reduction oeis-a059998.R2.H2.R1.H2.R1.H4.R1 of step oeis-a059998.R2.H2.R1.H2.R1.H4
-- Credit: @Eloitor

namespace OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1

/-!
The even inputs force binary Goldbach. Conversely the same binary representation
serves two successive inputs, by adjoining 2 or 3. Below we verify all even
sums through 4,000,000 in the kernel, with the optimal uniform bound 751 on
one summand. Beyond this range we remove the cases with a summand at most
751 or two equal primes. The remaining primes have the forms 6a+1 and 6a+5.
The three possible pairings give separate problems.
-/

/-- Opposite residues, with 6a+1 paired with 6b+5. -/
def H1 : Prop :=
  ∀ k : ℕ, 4000000 < 6*k →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k - p).Prime) →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 1).Prime ∧ (6*b + 5).Prime

/-- Two primes congruent to 1 modulo 6. -/
def H2 : Prop :=
  ∀ k : ℕ, 4000000 < 6*k + 2 → ¬ (3*k + 1).Prime →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 2 - p).Prime) →
    ∃ a b : ℕ, a + b = k ∧ (6*a + 1).Prime ∧ (6*b + 1).Prime

/-- Two primes congruent to 5 modulo 6. -/
def H3 : Prop :=
  ∀ k : ℕ, 4000000 < 6*k + 4 → ¬ (3*k + 2).Prime →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 4 - p).Prime) →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime

/-- The quotient of two Mersenne numbers has a bit at every multiple of d
below d*k. Only this direction is needed to rule out composites. -/
lemma periodic_bit (d k i : ℕ) (hd : 0 < d) (hi : i < k) :
    Nat.testBit ((((1 : ℕ) <<< (d * k)) - 1) / ((1 <<< d) - 1)) (d * i) = true := by
  have hb : 2 ≤ (2 : ℕ) ^ d := Nat.one_lt_two_pow hd.ne'
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul,
    ← Nat.geomSum_eq hb]
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [geom_sum_succ]
    cases i with
    | zero =>
      rw [mul_zero, Nat.testBit_zero, Nat.add_mod, Nat.mul_mod]
      have h : (2 : ℕ) ^ d % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hd.ne')
      simp [h]
    | succ i =>
      rw [Nat.mul_succ, Nat.testBit_add, Nat.mul_comm ((2 : ℕ) ^ d)]
      have div (a : ℕ) : (a * 2 ^ d + 1) / 2 ^ d = a :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      rw [div]
      exact ih i (by omega)

/-- Reading one bit of a union of masks is an existential test. -/
lemma union_bit (L : List ℕ) (f : ℕ → ℕ) (a n : ℕ) :
    Nat.testBit (L.foldl (fun w i => w ||| f i) a) n = true ↔
      a.testBit n = true ∨ ∃ i ∈ L, (f i).testBit n = true := by
  induction L generalizing a with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    simp only [or_and_right, exists_or, exists_eq_left, or_assoc]

/-- For a composite in range the least prime divisor contributes a mark,
starting at twice that divisor so that the divisor itself survives.
The initial mask 3 excludes 0 and 1. We can skip divisors above 47
that share a factor with 47 factorial, since none of them is prime. -/
lemma sieve_sound (N D : ℕ) (hD : N < (D + 2)^2) :
    let row := fun d : ℕ =>
      ((((1 : ℕ) <<< (d * (N / d + 1))) - 1) / ((1 <<< d) - 1)) <<< (2 * d)
    let indices := (List.range D).filter fun i =>
      decide (i + 2 ≤ 47) || Nat.gcd (i + 2) (Nat.factorial 47) == 1
    let sieve := indices.foldl (fun w i => w ||| row (i + 2)) 3
    let mask := ((1 : ℕ) <<< (N + 1)) - 1
    let primes := mask ^^^ (sieve &&& mask)
    ∀ n : ℕ, n ≤ N → primes.testBit n = true → n.Prime := by
  intro row indices sieve mask primes n hn hit
  have hm : mask.testBit n = true := by
    unfold mask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have miss : sieve.testBit n ≠ true := by
    intro hs
    unfold primes at hit
    rw [Nat.testBit_xor, Nat.testBit_and, hs, hm] at hit
    contradiction
  change ¬ Nat.testBit (indices.foldl (fun w i => w ||| row (i + 2)) 3) n = true at miss
  rw [union_bit] at miss
  have hn2 : 2 ≤ n := by
    by_contra! h
    apply miss
    left
    interval_cases n <;> decide
  by_contra bad
  let d := n.minFac
  have hprime : d.Prime := Nat.minFac_prime (by omega)
  have hd := hprime.two_le
  have hsq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) bad
  have hbound : d < D + 2 := by nlinarith
  obtain ⟨k, hk⟩ : d ∣ n := Nat.minFac_dvd n
  have hdk : d ≤ k := Nat.le_of_mul_le_mul_left (by rw [← hk, ← pow_two]; exact hsq) (by omega)
  have hdiv : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm, ← hk]; exact hn)
  apply miss
  right
  refine ⟨d - 2, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · rw [Nat.sub_add_cancel hd, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact or_iff_not_imp_left.mpr fun h => (hprime.coprime_factorial_of_lt (by omega)).gcd_eq_one
  rw [Nat.sub_add_cancel hd]
  unfold row
  have ht : n = d * (k - 2) + 2 * d := by
    rw [Nat.mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel (by omega), ← hk]
  rw [Nat.testBit_shiftLeft, show n - 2 * d = d * (k - 2) by omega]
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), periodic_bit d _ _ (by omega) (by omega)⟩

/-- If the union of translates of the prime mask covers a bit, read off
a representation. This argument does not require completeness of the sieve. -/
lemma sum_of_bit (N B P n : ℕ) (hn : n ≤ N)
    (hp : ∀ i : ℕ, i ≤ N → P.testBit i = true → i.Prime)
    (hit : Nat.testBit ((List.range B).foldl
      (fun w i => w ||| (if P.testBit i then P <<< i else 0)) 0) n = true) :
    ∃ p q : ℕ, p < B ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [union_bit, Nat.zero_testBit] at hit
  obtain ⟨i, hiB, hi⟩ := hit.resolve_left (by decide)
  split at hi
  next h =>
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨i, n - i, List.mem_range.mp hiB, hp i (by omega) h, hp _ (by omega) hi.2, by omega⟩
  next => simp at hi

/-- A sufficient condition for all even numbers in [4,N] to be sums of
two primes. D controls the trial divisors and B the number of shifts.
Bit i of P represents a candidate prime. Shifting by another candidate
marks their sum. The target mask has bits at 4, 6, ..., 2 * (N / 2). -/
lemma binary_of_certificate (N D B : ℕ) (hD : N < (D + 2)^2)
    (cert :
      let row := fun d : ℕ =>
        ((((1 : ℕ) <<< (d * (N / d + 1))) - 1) / ((1 <<< d) - 1)) <<< (2 * d)
      let indices := (List.range D).filter fun i =>
        decide (i + 2 ≤ 47) || Nat.gcd (i + 2) (Nat.factorial 47) == 1
      let sieve := indices.foldl (fun w i => w ||| row (i + 2)) 3
      let mask := ((1 : ℕ) <<< (N + 1)) - 1
      let P := mask ^^^ (sieve &&& mask)
      let sums := (List.range B).foldl
        (fun w i => w ||| (if P.testBit i then P <<< i else 0)) 0
      let evens := ((((1 : ℕ) <<< (2 * (N / 2 - 1))) - 1) / ((1 <<< 2) - 1)) <<< 4
      sums &&& evens = evens)
    (n : ℕ) (h : 4 ≤ n) (hu : n ≤ N) (he : n % 2 = 0) :
    ∃ p q : ℕ, p < B ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  have hh := congrArg (fun w : ℕ => w.testBit n) cert
  change Nat.testBit (_ &&& _) n = _ at hh
  rw [Nat.testBit_and] at hh
  have heven : Nat.testBit (((((1 : ℕ) <<< (2 * (N / 2 - 1))) - 1) / ((1 <<< 2) - 1)) <<< 4) n = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, show n - 4 = 2 * (n / 2 - 2) by omega]
    exact ⟨decide_eq_true h, periodic_bit 2 _ _ (by omega) (by omega)⟩
  rw [heven, Bool.and_true] at hh
  exact sum_of_bit N B _ n hu (sieve_sound N D hD) hh

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma binary_range_small (n : ℕ) (h : 4 ≤ n) (hu : n ≤ 4000000) (he : n % 2 = 0) :
    ∃ p q : ℕ, p < 752 ∧ p.Prime ∧ q.Prime ∧ p + q = n :=
  binary_of_certificate 4000000 1999 752 (by decide) (by decide +kernel) n h hu he

lemma binary_range (n : ℕ) (h : 4 ≤ n) (hu : n ≤ 4000000) (he : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨p, q, _, hpq⟩ := binary_range_small n h hu he
  exact ⟨p, q, hpq⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The uniform bound 751 on one summand is sharp in this interval.
For each smaller candidate, a proper divisor rules out one of the two terms. -/
lemma sharp_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hs : p + q = 3807404) :
    751 ≤ p := by
  by_contra! h
  have check : (List.range 751).all (fun i =>
      decide (i < 2) || (List.range 1951).any (fun j =>
        (decide (j + 2 < i) && i % (j + 2) == 0) ||
        (3807404 - i) % (j + 2) == 0)) = true := by decide +kernel
  have ht := List.all_eq_true.mp check p (List.mem_range.mpr h)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, show 3807404 - p = q by omega] at ht
  obtain hlt | ⟨j, hj, hjp | hjq⟩ := ht
  · exact (not_lt.mpr hp.two_le) hlt
  · have := hp.eq_one_or_self_of_dvd (j + 2) (Nat.dvd_of_mod_eq_zero hjp.2)
    omega
  · have := hq.eq_one_or_self_of_dvd (j + 2) (Nat.dvd_of_mod_eq_zero hjq)
    have := List.mem_range.mp hj
    omega

lemma binary_all (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  by_cases hu : n ≤ 4000000
  · exact binary_range n hn hu he
  by_cases small : ∃ p : ℕ, p < 752 ∧ p.Prime ∧ (n - p).Prime
  · obtain ⟨p, hp, hpp, hq⟩ := small
    exact ⟨p, n - p, hpp, hq, by omega⟩
  have large : ∀ p : ℕ, p < 752 → p.Prime → ¬ (n - p).Prime :=
    fun p hp hpp hq => small ⟨p, hp, hpp, hq⟩
  by_cases mid : (n / 2).Prime
  · exact ⟨n / 2, n / 2, mid, mid, by omega⟩
  obtain ⟨k, hk | hk | hk⟩ : ∃ k : ℕ, n = 6*k ∨ n = 6*k + 2 ∨ n = 6*k + 4 :=
    ⟨n / 6, by omega⟩
  · subst n
    obtain ⟨a, b, hab, ha, hb⟩ := h1 k (by omega) large
    exact ⟨_, _, ha, hb, by omega⟩
  · subst n
    rw [show (6*k + 2) / 2 = 3*k + 1 by omega] at mid
    obtain ⟨a, b, hab, ha, hb⟩ := h2 k (by omega) mid large
    exact ⟨_, _, ha, hb, by omega⟩
  · subst n
    rw [show (6*k + 4) / 2 = 3*k + 2 by omega] at mid
    obtain ⟨a, b, hab, ha, hb⟩ := h3 k (by omega) mid large
    exact ⟨_, _, ha, hb, by omega⟩

lemma lift_pair (n : ℕ) (hn : 5 < n)
    (pairs : ∀ m : ℕ, 4 ≤ m → m ≤ n - 2 → m % 2 = 0 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  by_cases he : n % 2 = 0
  · obtain ⟨p, q, hp, hq, hs⟩ := pairs (n - 2) (by omega) le_rfl (by omega)
    exact ⟨p, q, 2, hp, hq, Nat.prime_two, by omega⟩
  · obtain ⟨p, q, hp, hq, hs⟩ := pairs (n - 3) (by omega) (by omega) (by omega)
    exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

/-- Unconditional finite part, including the last odd input. -/
lemma ternary_range (n : ℕ) (hn : 5 < n) (hu : n ≤ 4000003) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n :=
  lift_pair n hn fun m hm hmn he => binary_range m hm (by omega) he

lemma even_obstruction (n : ℕ) (he : n % 2 = 0)
    (h : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n + 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨p, q, r, hp, hq, hr, hs⟩ := h
  rcases hp.eq_two_or_odd with h | h
  · exact ⟨q, r, hq, hr, by omega⟩
  rcases hq.eq_two_or_odd with h' | h'
  · exact ⟨p, r, hp, hr, by omega⟩
  have := hr.eq_two_or_odd
  exact ⟨p, q, hp, hq, by omega⟩

/-- For the reverse implication the omitted small range is supplied by the
certificate. Every even triple contains a 2. -/
lemma binary_of_step (h : OMA.R_oeis_a059998_R2_H2_R1_H2_R1.H4)
    (n : ℕ) (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  by_cases hu : n ≤ 4000000
  · exact binary_range n hn hu he
  exact even_obstruction n he (h (n + 2) (by omega) (by omega))

lemma residue (p : ℕ) (hp : p.Prime) (hl : 752 ≤ p) :
    p = 6 * (p / 6) + 1 ∨ p = 6 * (p / 6) + 5 := by
  have h2 := hp.eq_two_or_odd
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  omega

/-- After removal of all small summands, the residues of the two primes
determine exactly one of the three patterns. -/
lemma patterns (n : ℕ) (hs : ∀ p : ℕ, p < 752 → p.Prime → ¬ (n - p).Prime)
    (pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    ∃ a b : ℕ,
      (n = 6 * (a + b + 1) ∧ (6*a + 1).Prime ∧ (6*b + 5).Prime) ∨
      (n = 6 * (a + b) + 2 ∧ (6*a + 1).Prime ∧ (6*b + 1).Prime) ∨
      (n = 6 * (a + b + 1) + 4 ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime) := by
  obtain ⟨p, q, hp, hq, hn⟩ := pair
  have lp : 752 ≤ p := le_of_not_gt fun h =>
    hs p h hp (by rwa [show n - p = q by omega])
  have lq : 752 ≤ q := le_of_not_gt fun h =>
    hs q h hq (by rwa [show n - q = p by omega])
  rcases residue p hp lp with ep | ep <;> rcases residue q hq lq with eq | eq
  · exact ⟨p/6, q/6, Or.inr (Or.inl ⟨by omega, ep ▸ hp, eq ▸ hq⟩)⟩
  · exact ⟨p/6, q/6, Or.inl ⟨by omega, ep ▸ hp, eq ▸ hq⟩⟩
  · exact ⟨q/6, p/6, Or.inl ⟨by omega, eq ▸ hq, ep ▸ hp⟩⟩
  · exact ⟨p/6, q/6, Or.inr (Or.inr ⟨by omega, ep ▸ hp, eq ▸ hq⟩)⟩

lemma necessary (h : OMA.R_oeis_a059998_R2_H2_R1_H2_R1.H4) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hs
    obtain ⟨a, b, ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩⟩ :=
      patterns (6*k) hs (binary_of_step h _ (by omega) (by omega))
    · exact ⟨a, b, by omega, ha, hb⟩
    · omega
    · omega
  · intro k hk _ hs
    obtain ⟨a, b, ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩⟩ :=
      patterns (6*k + 2) hs (binary_of_step h _ (by omega) (by omega))
    · omega
    · exact ⟨a, b, by omega, ha, hb⟩
    · omega
  · intro k hk _ hs
    obtain ⟨a, b, ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩⟩ :=
      patterns (6*k + 4) hs (binary_of_step h _ (by omega) (by omega))
    · omega
    · omega
    · exact ⟨a, b, by omega, ha, hb⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a059998_R2_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 n _ hn
  exact lift_pair n hn fun m hm _ he => binary_all h1 h2 h3 m hm he

end OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1
