import OMAReductions.R_OeisA185150_conjecture_R1

-- Reduction OeisA185150.conjecture.R1.H2.R2 of step OeisA185150.conjecture.R1.H2
-- Credit: @Eloitor

/-
## A sieve with an explicit correction for products of two primes

First we verify the next 100 indices after 10^9 directly. Each certificate
lists n, p, a square root of n modulo p, a Lucas witness for p and the
distinct prime divisors of p-1. The kernel checks the numerical data.

For larger indices we use three estimates.
Keep the integers m in the square interval whose least prime factor cubed
is at least (n+1)². Every prime survives. Each surviving composite factors
uniquely as p q with p ≤ n < q, so we can count it by counting primes q in
a quotient interval. For the weight 1 + (n/m), the primes contribute
exactly twice Sun's count. Even charging every composite the maximum
weight 2 gives a useful lower bound.

Write T = n / log₂ n, with integer rounding. The three estimates below
ask for more than 9T/4 survivors, a character sum of at least -T/10,
and at most 21T/20 surviving composites. They imply 40 a(n) > T.
Only the second estimate involves a character, and it is over the whole
sifted set. For square n the character is nonnegative term by term.

The constants are motivated by a heuristic. Integrating the prime density
for the smaller factor from n^(2/3) to n predicts a composite count of
about (log 2) n / log n, since the integral of 2/(t(2-t)) from 2/3 to 1
is log 2. Including primes suggests about (1 + log 2) n / log n survivors.
These estimates remain hypotheses. The decomposition and the bound in
terms of the three sums are unconditional for n ≥ 2.
-/

namespace OMA.R_OeisA185150_conjecture_R1_H2_R2

open Finset

/-- Lower bound for the size of the sifted set. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ^ 9 + 100 < n →
    9 * (n / n.log2) <
      4 * ((Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)).card

/-- One-sided character estimate, needed only for nonsquares. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 9 + 100 < n → ¬ IsSquare n →
    -((n / n.log2 : ℕ) : ℤ) ≤
      10 * ∑ m ∈ (Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3),
        jacobiSym (n : ℤ) m

/-- Average upper bound for prime counts in the quotient intervals. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 9 + 100 < n →
    20 * (∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
      (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))) ≤
        21 * (n / n.log2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Oppermann.oppermann_conjecture.parts.i.R1.H2.R2.lean#L91-L99 (via LTS Wiki)
lemma minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p < q) :
    (p*q).minFac = p := by
  have product : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hm := Nat.minFac_prime (n := p*q) (by omega)
  have small := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with d | d
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp d
  · have e := (Nat.prime_dvd_prime_iff_eq hm hq).mp d
    omega

/-- A composite survivor has prime factors on opposite sides of n. -/
lemma rough_split {n m : ℕ} (hn : 2 ≤ n) (hl : n^2 < m) (hu : m < (n+1)^2)
    (hr : (n+1)^2 ≤ m.minFac^3) (hc : ¬ m.Prime) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ n ∧ n < q ∧ m = m.minFac * q := by
  obtain ⟨q, hq, hpq, he⟩ :=
    semiprime_of_rough_composite (by nlinarith : 1 < m) hc (hu.trans_le hr)
  refine ⟨q, hq, ?_, ?_, he⟩
  · by_contra! h
    have h' := Nat.mul_le_mul h (h.trans_le hpq)
    rw [← he] at h'
    exact hu.not_ge (by simpa only [pow_two] using h')
  · by_contra! h
    have h' := Nat.mul_le_mul (hpq.trans h) h
    rw [← he, ← pow_two] at h'
    exact hl.not_ge h'

/-- The bijection works with arbitrary weights, including signed characters. -/
-- Adapted from the unweighted count in the lower Oppermann interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Oppermann.oppermann_conjecture.parts.i.R1.H2.R2.lean#L103-L167 (via LTS Wiki)
lemma sum_composites {M : Type} [AddCommMonoid M] (n : ℕ) (hn : 2 ≤ n) (w : ℕ → M) :
    (∑ m ∈ ((Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)).filter
        (fun m => ¬ m.Prime), w m) =
    ∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
      ∑ q ∈ (Ioc (n^2 / p) ((n^2 + 2*n) / p)).filter Nat.Prime, w (p*q) := by
  let P := n.primesLE.filter (fun p => (n+1)^2 ≤ p^3)
  let Q := fun p : ℕ => (Ioc (n^2 / p) ((n^2 + 2*n) / p)).filter Nat.Prime
  let S := ((Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)).filter
    (fun m => ¬ m.Prime)
  change (∑ m ∈ S, w m) = ∑ p ∈ P, ∑ q ∈ Q p, w (p*q)
  have back {p q : ℕ} (hP : p ∈ P) (hQ : q ∈ Q p) :
      p*q ∈ S ∧ (p*q).minFac = p := by
    obtain ⟨hp', hcut⟩ := mem_filter.mp hP
    obtain ⟨hpn, hp⟩ := Nat.mem_primesLE.mp hp'
    obtain ⟨hb, hq⟩ := mem_filter.mp hQ
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
    have hlo := (Nat.div_lt_iff_lt_mul hp.pos).mp hl
    have hhi := (Nat.le_div_iff_mul_le hp.pos).mp hu
    rw [Nat.mul_comm q p] at hlo hhi
    have hnq : n < q := by
      by_contra! h
      exact hlo.not_ge (by simpa only [pow_two] using Nat.mul_le_mul hpn h)
    have hmin := minFac_pair hp hq (hpn.trans_lt hnq)
    have hc : ¬ (p*q).Prime := by
      intro h
      have := h.minFac_eq.symm.trans hmin
      nlinarith [hp.two_le, hq.two_le]
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlo, ?_⟩, ?_⟩, hc⟩, hmin⟩
    · nlinarith
    · rwa [hmin]
  rw [sum_sigma' P Q]
  apply sum_bij' (fun m _ => (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ))
    (fun z _ => z.1 * z.2)
  · intro m hm
    obtain ⟨hs, hc⟩ := mem_filter.mp hm
    obtain ⟨hb, hr⟩ := mem_filter.mp hs
    obtain ⟨hl, hu⟩ := mem_Ioo.mp hb
    obtain ⟨q, hq, hpn, _, he⟩ := rough_split hn hl hu hr hc
    have hp := Nat.minFac_prime (n := m) (by nlinarith)
    have hdiv : m / m.minFac = q := by
      conv_lhs => lhs; rw [he]
      exact Nat.mul_div_cancel_left q hp.pos
    rw [hdiv]
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn, hp⟩, hr⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hq⟩⟩
    · apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      simpa only [Nat.mul_comm q m.minFac, ← he] using hl
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      rw [Nat.mul_comm q m.minFac, ← he]
      nlinarith
  · rintro ⟨p, q⟩ h
    obtain ⟨hP, hQ⟩ := mem_sigma.mp h
    exact (back hP hQ).1
  · exact fun m _ => Nat.mul_div_cancel' (Nat.minFac_dvd m)
  · rintro ⟨p, q⟩ h
    obtain ⟨hP, hQ⟩ := mem_sigma.mp h
    have hp := Nat.prime_of_mem_primesLE (mem_filter.mp hP).1
    change (⟨(p*q).minFac, p*q / (p*q).minFac⟩ : Σ _ : ℕ, ℕ) = ⟨p, q⟩
    rw [(back hP hQ).2, Nat.mul_div_cancel_left q hp.pos]
  · intro m _
    exact congrArg w (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm

/-- Count a quotient interval by subtracting initial segments of primes. -/
lemma primes_Ioc {a b : ℕ} (h : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = b.primeCounting - a.primeCounting := by
  have he : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext x
    by_cases hx : x.Prime <;> simp [Nat.mem_primesLE, hx, and_comm]
  rw [he, card_sdiff_of_subset (Nat.primesLE_mono h),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- Every surviving composite is counted exactly once in the correction. -/
lemma rough_count (n : ℕ) (hn : 2 ≤ n) :
    (((Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)).filter
      (fun m => ¬ m.Prime)).card =
    ∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
      (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p)) := by
  have he := sum_composites n hn (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  rw [he]
  exact sum_congr rfl fun p _ =>
    primes_Ioc (Nat.div_le_div_right (Nat.le_add_right (n^2) (2*n)))

/-- The prime part of the weighted sieve is exact. In this interval each
prime is odd and coprime to n, hence its weight is either zero or two. -/
lemma prime_weight (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ ((Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)).filter
        Nat.Prime, (1 + jacobiSym (n : ℤ) p)) = 2 * (OeisA185150.a n : ℤ) := by
  unfold OeisA185150.a
  rw [sum_filter, sum_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl ?_
  intro p hp
  have hlo := (mem_Ioo.mp hp).1
  have hnp : n < p := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt hlo
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  by_cases h : p.Prime
  · have hne : p ≠ 2 := by omega
    have hr : (n+1)^2 ≤ p.minFac^3 := by
      rw [h.minFac_eq]
      exact (Nat.pow_le_pow_left (show n+1 ≤ p from hnp) 2).trans
        (Nat.pow_le_pow_right h.pos (by decide))
    have hg : (n : ℤ).gcd (p : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_of_lt_prime (by omega) hnp h).symm
    rw [if_pos hr, if_pos h]
    rcases jacobiSym.eq_one_or_neg_one hg with e | e <;> norm_num [h, hne, e]
  · simp [h]

/-- Exact separation of the prime term and the bilinear character sum.
A common factor of n and a composite contributes weight one, so no
coprimality assumption on the sifted set is needed. -/
lemma weighted_identity (n : ℕ) (hn : 2 ≤ n) :
    let R := (Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)
    (R.card : ℤ) + (∑ m ∈ R, jacobiSym (n : ℤ) m) =
      2 * (OeisA185150.a n : ℤ) +
      ∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
        ∑ q ∈ (Ioc (n^2 / p) ((n^2 + 2*n) / p)).filter Nat.Prime,
          (1 + jacobiSym (n : ℤ) p * jacobiSym (n : ℤ) q) := by
  intro R
  let w := fun m => 1 + jacobiSym (n : ℤ) m
  have he : (R.card : ℤ) + (∑ m ∈ R, jacobiSym (n : ℤ) m) = ∑ m ∈ R, w m := by
    simp [w, sum_add_distrib]
  rw [he, ← sum_filter_add_sum_filter_not R Nat.Prime w, prime_weight n hn,
    sum_composites n hn w]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hqq := (mem_filter.mp hq).2
  exact congrArg (fun x : ℤ => 1 + x) (jacobiSym.mul_right' n hpp.ne_zero hqq.ne_zero)

/-- A lower bound for twice Sun's count with a character-free correction. -/
lemma sieve_bound (n : ℕ) (hn : 2 ≤ n) :
    let R := (Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)
    let B := ∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
      (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))
    (R.card : ℤ) + (∑ m ∈ R, jacobiSym (n : ℤ) m) - 2 * (B : ℤ) ≤
      2 * (OeisA185150.a n : ℤ) := by
  intro R B
  let w := fun m => 1 + jacobiSym (n : ℤ) m
  let C := R.filter (fun m => ¬ m.Prime)
  have hc : C.card = B := rough_count n hn
  have hw : (∑ m ∈ C, w m) ≤ 2 * (B : ℤ) := by
    calc
      _ ≤ ∑ _m ∈ C, (2 : ℤ) := by
        refine sum_le_sum fun m _ => ?_
        change 1 + jacobiSym (n : ℤ) m ≤ 2
        rcases jacobiSym.trichotomy n m with h | h | h <;> omega
      _ = _ := by simp [hc, mul_comm]
  have hs := sum_filter_add_sum_filter_not R Nat.Prime w
  have hp : (∑ p ∈ R.filter Nat.Prime, w p) = 2 * (OeisA185150.a n : ℤ) :=
    prime_weight n hn
  rw [hp] at hs
  have ht : (∑ m ∈ R, w m) = (R.card : ℤ) + ∑ m ∈ R, jacobiSym (n : ℤ) m := by
    simp [w, sum_add_distrib]
  rw [← ht, ← hs]
  exact sub_le_iff_le_add.mpr (add_le_add_right hw _)

/-- For a square numerator no cancellation estimate is necessary. -/
lemma square_weight {n : ℕ} (hs : IsSquare n) (s : Finset ℕ) :
    0 ≤ ∑ m ∈ s, jacobiSym (n : ℤ) m := by
  obtain ⟨r, rfl⟩ := hs
  refine sum_nonneg fun m _ => ?_
  rw [Nat.cast_mul, jacobiSym.mul_left]
  exact mul_self_nonneg _

/-- The three estimates give a quantitative margin after the subtraction. -/
lemma quantitative (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 10 ^ 9 + 100 < n) :
    n / n.log2 < 40 * OeisA185150.a n := by
  let R := (Ioo (n^2) ((n+1)^2)).filter (fun m => (n+1)^2 ≤ m.minFac^3)
  have hc : -((n / n.log2 : ℕ) : ℤ) ≤ 10 * ∑ m ∈ R, jacobiSym (n : ℤ) m := by
    by_cases hs : IsSquare n
    · exact (neg_nonpos.mpr (Int.natCast_nonneg _)).trans
        (mul_nonneg (by decide) (square_weight hs R))
    · exact h₂ n hn hs
  have hr := h₁ n hn
  have hb := h₃ n hn
  have hw := sieve_bound n (by omega)
  dsimp only at hw
  unfold R at hc
  omega

/- ## Direct certificates just beyond the published range -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4756846.R1.lean#L72-L80 (via LTS Wiki)
private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

/-- Binary modular exponentiation for a Lucas certificate, using k bits. -/
lemma cast_binary (p k a e : ℕ) (he : e < 2 ^ k) :
    let power := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
      (fun _ f b i => ((if i % 2 = 0 then 1 else b) * f (b*b%p) (i/2)) % p) k
    (power a e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing a e with
  | zero =>
    have : e = 0 := by omega
    subst e
    simp
  | succ k ih =>
    rw [pow_succ] at he
    have hh := ih (a*a%p) (e/2) (by omega)
    dsimp only at hh ⊢
    rw [ZMod.natCast_mod, Nat.cast_mul, hh, ZMod.natCast_mod, Nat.cast_mul, ← pow_two,
      ← pow_mul]
    split
    · rw [Nat.cast_one, one_mul, show 2 * (e / 2) = e by omega]
    · rw [← pow_succ', show 2 * (e / 2) + 1 = e by omega]

/-- A Lucas witness g for p and a square root r of n modulo p suffice.
The distinct prime divisors of p-1 can be supplied without multiplicities. -/
-- Adapted from the Lucas argument in prime_from_factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4756846.R1.lean#L82-L96 (via LTS Wiki)
lemma certify (n p r g : ℕ) (f : List ℕ)
    (test :
      let power := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
        (fun _ u b i => ((if i % 2 = 0 then 1 else b) * u (b*b%p) (i/2)) % p) 60
      2 ≤ n ∧ n^2 < p ∧ p < (n+1)^2 ∧ p - 1 < 2^60 ∧
      r*r % p = n ∧ p - 1 ∣ f.prod ^ 60 ∧ power g (p-1) = 1 ∧
      ∀ q ∈ f, q.Prime ∧ power g ((p-1)/q) % p ≠ 1 % p) :
    0 < OeisA185150.a n := by
  obtain ⟨hn, hl, hu, hb, hr, hf, hg, hq⟩ := test
  have hp : p.Prime := by
    refine lucas_primality p (g : ZMod p) ?_ ?_
    · have h := cast_binary p 60 g (p-1) hb
      dsimp only at h
      rw [hg, Nat.cast_one] at h
      exact h.symm
    · intro q hpr hd hpow
      have hm := mem_prime_factors hpr f (fun d hd => (hq d hd).1)
        (hpr.dvd_of_dvd_pow (hd.trans hf))
      have h := cast_binary p 60 g ((p-1)/q) ((Nat.div_le_self _ _).trans_lt hb)
      dsimp only at h
      rw [hpow, ← Nat.cast_one (R := ZMod p)] at h
      exact (hq q hm).2 ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp h)
  have hnp : n < p := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt hl
  have hj : jacobiSym (n : ℤ) p = 1 := by
    let : Fact p.Prime := ⟨hp⟩
    have hn0 : (n : ZMod p) ≠ 0 := by
      exact fun he => (not_le.mpr hnp)
        (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp he))
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff' p hn0]
    refine ⟨(r : ZMod p), ?_⟩
    rw [← Nat.cast_mul, ← ZMod.natCast_mod (r*r) p, hr]
  unfold OeisA185150.a
  rw [Finset.sum_boole]
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨hl, hu⟩, hp, by omega, hj⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_0 (n : ℕ) (hl : 1000000001 ≤ n) (hu : n ≤ 1000000010) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000001 1000000003620732929 200581627641021671 3
      [2, 11, 19, 181, 239, 317] (by decide +kernel)
  · exact certify 1000000002 1000000005905410049 44392617457754572 3
      [2, 7, 11, 23, 37, 83, 131, 359] (by decide +kernel)
  · exact certify 1000000003 1000000007903232001 2561296340779038 11
      [2, 3, 5, 7, 19, 23, 31, 61, 83, 113] (by decide +kernel)
  · exact certify 1000000004 1000000008364228609 282572622854552982 14
      [2, 3, 11, 83, 89, 113, 389] (by decide +kernel)
  · exact certify 1000000005 1000000011096883201 322396331875287952 13
      [2, 3, 5, 23, 29, 73, 103, 113, 359] (by decide +kernel)
  · exact certify 1000000006 1000000012464977921 438464255168199044 6
      [2, 5, 11, 29, 61, 181, 211, 331, 397] (by decide +kernel)
  · exact certify 1000000007 1000000015969689601 291498665643424389 7
      [2, 3, 5, 19, 103, 107, 139, 199, 281] (by decide +kernel)
  · exact certify 1000000008 1000000016949964801 255893343837701164 53
      [2, 3, 5, 7, 11, 29, 41, 43, 47, 73, 241] (by decide +kernel)
  · exact certify 1000000009 1000000018995425281 435105449155589130 13
      [2, 3, 5, 7, 29, 41, 89, 137, 193, 277] (by decide +kernel)
  · exact certify 1000000010 1000000020041674753 403580646671937792 5
      [2, 3, 19, 29, 107, 157, 191, 241] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_10 (n : ℕ) (hl : 1000000011 ≤ n) (hu : n ≤ 1000000020) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000011 1000000022028307457 149905532278919407 3
      [2, 13, 19, 29, 37, 41, 43, 83, 149] (by decide +kernel)
  · exact certify 1000000012 1000000024724325377 480922701170058414 3
      [2, 19, 53, 71, 89, 149, 163] (by decide +kernel)
  · exact certify 1000000013 1000000026005733377 221285594769653939 3
      [2, 13, 17, 71, 97, 379, 389] (by decide +kernel)
  · exact certify 1000000014 1000000028228431361 409980555743840852 3
      [2, 5, 13, 23, 29, 43, 83, 107, 223] (by decide +kernel)
  · exact certify 1000000015 1000000030839708673 236213948699046620 7
      [2, 3, 17, 59, 73, 151, 193, 211, 241] (by decide +kernel)
  · exact certify 1000000016 1000000032889213441 487153592700305632 11
      [2, 3, 5, 7, 17, 97, 113, 131, 277] (by decide +kernel)
  · exact certify 1000000017 1000000034126131201 398691940722853473 17
      [2, 3, 5, 29, 67, 181, 193, 199, 241] (by decide +kernel)
  · exact certify 1000000018 1000000037068865537 396012527903709500 5
      [2, 11, 17, 19, 41, 67, 179, 397] (by decide +kernel)
  · exact certify 1000000019 1000000038573834241 82036481779657375 21
      [2, 3, 5, 53, 227, 331, 337, 379] (by decide +kernel)
  · exact certify 1000000020 1000000041265668097 236452966819787467 10
      [2, 3, 31, 43, 191, 367, 379, 383] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_20 (n : ℕ) (hl : 1000000021 ≤ n) (hu : n ≤ 1000000030) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000021 1000000042153082881 303566943993243552 58
      [2, 3, 5, 7, 13, 89, 151, 331, 359] (by decide +kernel)
  · exact certify 1000000022 1000000045399080961 54833604528649177 19
      [2, 3, 5, 13, 17, 53, 73, 139, 317] (by decide +kernel)
  · exact certify 1000000023 1000000046626234369 32898905646996460 23
      [2, 3, 11, 13, 67, 191, 241, 257, 359] (by decide +kernel)
  · exact certify 1000000024 1000000049340364801 326159236699266736 23
      [2, 3, 5, 7, 13, 37, 139, 197, 241, 293] (by decide +kernel)
  · exact certify 1000000025 1000000050326323201 102091569191286837 19
      [2, 3, 5, 7, 11, 199, 251, 281] (by decide +kernel)
  · exact certify 1000000026 1000000053201682433 93634636500787159 3
      [2, 37, 71, 89, 101, 157, 163] (by decide +kernel)
  · exact certify 1000000027 1000000054908223489 137924179344845099 11
      [2, 3, 7, 29, 31, 113, 331] (by decide +kernel)
  · exact certify 1000000028 1000000057024512001 14072231373957901 7
      [2, 3, 5, 73, 149, 349, 397] (by decide +kernel)
  · exact certify 1000000029 1000000058729978881 138344991953558532 29
      [2, 3, 5, 7, 23, 31, 73, 79, 223] (by decide +kernel)
  · exact certify 1000000030 1000000060574220289 339022141379109999 7
      [2, 3, 11, 29, 89, 103, 211, 379] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_30 (n : ℕ) (hl : 1000000031 ≤ n) (hu : n ≤ 1000000040) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000031 1000000062089986049 402326939892112571 23
      [2, 7, 13, 31, 41, 43, 47, 127, 257] (by decide +kernel)
  · exact certify 1000000032 1000000064243761153 197082716260705125 5
      [2, 3, 11, 13, 19, 23, 37, 61, 73] (by decide +kernel)
  · exact certify 1000000033 1000000066478054401 412895551700701504 13
      [2, 3, 5, 11, 31, 37, 53, 227, 353] (by decide +kernel)
  · exact certify 1000000034 1000000068796579841 489709397328304326 3
      [2, 5, 11, 181, 199, 389] (by decide +kernel)
  · exact certify 1000000035 1000000070728888321 376884697703094886 17
      [2, 3, 5, 7, 13, 43, 131, 149, 251, 283] (by decide +kernel)
  · exact certify 1000000036 1000000073809924097 64038513745526031 3
      [2, 7, 13, 23, 47, 59, 73, 263, 313] (by decide +kernel)
  · exact certify 1000000037 1000000074035269633 61537202973601255 5
      [2, 3, 13, 23, 131, 173, 179, 397] (by decide +kernel)
  · exact certify 1000000038 1000000077540372481 336149785063093635 35
      [2, 3, 5, 11, 13, 23, 241, 277, 293] (by decide +kernel)
  · exact certify 1000000039 1000000079300935681 453038210430991691 7
      [2, 3, 5, 11, 101, 173, 239, 283, 313] (by decide +kernel)
  · exact certify 1000000040 1000000081601943553 17379183204213348 14
      [2, 3, 13, 31, 47, 223, 239, 241] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_40 (n : ℕ) (hl : 1000000041 ≤ n) (hu : n ≤ 1000000050) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000041 1000000083935796481 401428787584230683 11
      [2, 3, 5, 19, 53, 67, 283, 353] (by decide +kernel)
  · exact certify 1000000042 1000000085359841281 115646618859566975 31
      [2, 3, 5, 11, 13, 17, 43, 61, 67, 83] (by decide +kernel)
  · exact certify 1000000043 1000000087881940993 298131224053301949 5
      [2, 3, 7, 11, 167, 191, 347, 373] (by decide +kernel)
  · exact certify 1000000044 1000000088538587137 446885893646543147 17
      [2, 3, 7, 11, 13, 29, 67, 347] (by decide +kernel)
  · exact certify 1000000045 1000000090587463681 403505237556645066 29
      [2, 3, 5, 11, 13, 17, 31, 281, 397] (by decide +kernel)
  · exact certify 1000000046 1000000092432678913 209236464281637452 5
      [2, 3, 23, 31, 163, 223, 367] (by decide +kernel)
  · exact certify 1000000047 1000000095034268161 71161654971306687 17
      [2, 3, 5, 7, 23, 83, 199, 229, 263, 271] (by decide +kernel)
  · exact certify 1000000048 1000000096546913281 130932017050221363 19
      [2, 3, 5, 7, 13, 53, 83, 131] (by decide +kernel)
  · exact certify 1000000049 1000000098354216961 49284701696669947 71
      [2, 3, 5, 7, 11, 13, 17, 23, 197, 359] (by decide +kernel)
  · exact certify 1000000050 1000000100271384577 306311263463042130 17
      [2, 3, 7, 13, 37, 73, 109, 229, 239] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_50 (n : ℕ) (hl : 1000000051 ≤ n) (hu : n ≤ 1000000060) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000051 1000000102477824001 363721934963974161 13
      [2, 3, 5, 7, 17, 89, 103, 307] (by decide +kernel)
  · exact certify 1000000052 1000000104014340097 72188286491108940 5
      [2, 3, 37, 61, 103, 127, 193] (by decide +kernel)
  · exact certify 1000000053 1000000106374004737 293277511838463343 10
      [2, 3, 7, 11, 13, 29, 37, 97, 251, 389] (by decide +kernel)
  · exact certify 1000000054 1000000108591009793 83624213579018941 3
      [2, 7, 31, 53, 167, 349, 379] (by decide +kernel)
  · exact certify 1000000055 1000000110842478593 104885908879592578 3
      [2, 7, 11, 41, 113, 233, 263, 349] (by decide +kernel)
  · exact certify 1000000056 1000000112274458881 498928107705252494 19
      [2, 3, 5, 13, 17, 29, 103, 131, 173] (by decide +kernel)
  · exact certify 1000000057 1000000115368353793 492595420707297107 5
      [2, 3, 7, 11, 31, 41, 43, 97, 149, 223] (by decide +kernel)
  · exact certify 1000000058 1000000117648982017 13539315856518637 5
      [2, 3, 7, 29, 59, 61, 73, 83, 383] (by decide +kernel)
  · exact certify 1000000059 1000000118887910401 44103751690426928 11
      [2, 3, 5, 13, 17, 23, 83, 269, 397] (by decide +kernel)
  · exact certify 1000000060 1000000121239664641 394982289143415679 7
      [2, 3, 5, 37, 113, 157, 181, 271, 337] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_60 (n : ℕ) (hl : 1000000061 ≤ n) (hu : n ≤ 1000000070) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000061 1000000122869207041 77374726578654367 22
      [2, 3, 5, 7, 17, 31, 67, 97, 293, 331] (by decide +kernel)
  · exact certify 1000000062 1000000124697198593 143554794479550751 3
      [2, 11, 41, 47, 67, 73, 83, 173] (by decide +kernel)
  · exact certify 1000000063 1000000127696080897 395537041321312644 10
      [2, 3, 7, 11, 19, 43, 127, 281] (by decide +kernel)
  · exact certify 1000000064 1000000129713614849 379350164374834891 3
      [2, 7, 13, 17, 41, 131, 193, 239] (by decide +kernel)
  · exact certify 1000000065 1000000131102085121 417016962163402552 3
      [2, 5, 7, 151, 227, 293, 313, 317] (by decide +kernel)
  · exact certify 1000000066 1000000132781776897 38066735441182577 5
      [2, 3, 7, 11, 23, 43, 53, 73, 109, 181] (by decide +kernel)
  · exact certify 1000000067 1000000135872970753 274139825367152384 5
      [2, 3, 13, 19, 79, 89, 131, 283] (by decide +kernel)
  · exact certify 1000000068 1000000137810788353 325418271415338906 11
      [2, 3, 7, 19, 23, 101, 223, 257, 383] (by decide +kernel)
  · exact certify 1000000069 1000000138772459521 387599011056072059 26
      [2, 3, 5, 17, 19, 29, 331, 379] (by decide +kernel)
  · exact certify 1000000070 1000000141013601281 205108457397928187 3
      [2, 5, 7, 23, 31, 37, 47, 59, 103] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_70 (n : ℕ) (hl : 1000000071 ≤ n) (hu : n ≤ 1000000080) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000071 1000000142433605633 58065123276852011 3
      [2, 11, 17, 31, 37, 73, 193, 397] (by decide +kernel)
  · exact certify 1000000072 1000000144069104641 211387243427911444 13
      [2, 5, 7, 11, 17, 53, 71, 73, 89, 359] (by decide +kernel)
  · exact certify 1000000073 1000000147701323777 287028120661112435 5
      [2, 7, 19, 41, 47, 67, 71, 107, 197] (by decide +kernel)
  · exact certify 1000000074 1000000149312552961 301986182528567497 28
      [2, 3, 5, 11, 13, 19, 47, 109, 113, 199] (by decide +kernel)
  · exact certify 1000000075 1000000150182899713 22190606083217188 17
      [2, 3, 7, 11, 47, 53, 83, 223, 283] (by decide +kernel)
  · exact certify 1000000076 1000000153239552001 481685644217146402 28
      [2, 3, 5, 17, 19, 83, 347] (by decide +kernel)
  · exact certify 1000000077 1000000154370048001 46383834726259690 23
      [2, 3, 5, 13, 31, 103, 197, 311] (by decide +kernel)
  · exact certify 1000000078 1000000156269936641 122207988737508833 11
      [2, 5, 7, 13, 17, 29, 47, 89, 173] (by decide +kernel)
  · exact certify 1000000079 1000000159189880833 368048815614927328 5
      [2, 3, 23, 43, 53, 97, 131, 139, 293] (by decide +kernel)
  · exact certify 1000000080 1000000161357373441 408137747892682906 21
      [2, 3, 5, 11, 19, 37, 73, 139, 181, 191] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_80 (n : ℕ) (hl : 1000000081 ≤ n) (hu : n ≤ 1000000090) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000081 1000000163582601217 178598778578298657 10
      [2, 3, 7, 31, 43, 47, 79, 101, 193, 241] (by decide +kernel)
  · exact certify 1000000082 1000000164363558913 315541077862241525 5
      [2, 3, 19, 37, 61, 149, 167, 223] (by decide +kernel)
  · exact certify 1000000083 1000000166299250689 335206753786146452 7
      [2, 3, 11, 13, 79, 163, 193, 257] (by decide +kernel)
  · exact certify 1000000084 1000000168028160001 365522724134029896 14
      [2, 3, 5, 13, 43, 79, 83, 107] (by decide +kernel)
  · exact certify 1000000085 1000000171416322049 260402772917019855 3
      [2, 7, 29, 31, 41, 59, 113, 157] (by decide +kernel)
  · exact certify 1000000086 1000000172275200001 327625881239071335 14
      [2, 3, 5, 17, 67, 79, 397] (by decide +kernel)
  · exact certify 1000000087 1000000175213019137 289451655784860618 3
      [2, 13, 41, 79, 127, 157, 163, 223] (by decide +kernel)
  · exact certify 1000000088 1000000176416237569 276073287335791636 7
      [2, 3, 11, 13, 23, 29, 61, 113, 137, 139] (by decide +kernel)
  · exact certify 1000000089 1000000179191709697 292127369131665919 5
      [2, 3, 7, 11, 13, 37, 67, 109, 263] (by decide +kernel)
  · exact certify 1000000090 1000000181919032321 470232421035019622 3
      [2, 5, 13, 47, 73, 197, 223, 263, 379] (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma block_90 (n : ℕ) (hl : 1000000091 ≤ n) (hu : n ≤ 1000000100) :
    0 < OeisA185150.a n := by
  interval_cases n
  · exact certify 1000000091 1000000182973612033 57404300228200848 5
      [2, 3, 19, 131, 157, 211, 233, 353] (by decide +kernel)
  · exact certify 1000000092 1000000185893879809 249230595913088528 26
      [2, 3, 11, 19, 43, 79, 107, 359, 373] (by decide +kernel)
  · exact certify 1000000093 1000000187473131521 73249267389604565 3
      [2, 5, 13, 43, 79, 97, 101, 179] (by decide +kernel)
  · exact certify 1000000094 1000000189968384001 15000204889813771 7
      [2, 3, 5, 11, 59, 89, 349, 367] (by decide +kernel)
  · exact certify 1000000095 1000000191688243201 10510788676170327 17
      [2, 3, 5, 7, 13, 167, 193, 229, 359] (by decide +kernel)
  · exact certify 1000000096 1000000192947486721 22932278182819846 38
      [2, 3, 5, 11, 103, 131, 173, 229] (by decide +kernel)
  · exact certify 1000000097 1000000194677563393 466499750329365683 5
      [2, 3, 19, 23, 31, 89, 127, 283, 313] (by decide +kernel)
  · exact certify 1000000098 1000000196296777729 424343141564978350 31
      [2, 3, 13, 17, 37, 157, 199, 347] (by decide +kernel)
  · exact certify 1000000099 1000000198530957313 37142192730700553 10
      [2, 3, 13, 37, 137, 167, 317] (by decide +kernel)
  · exact certify 1000000100 1000000200885317633 339773477165236499 3
      [2, 7, 11, 13, 17, 37, 71, 181, 211] (by decide +kernel)

/-- The first 100 values above the OEIS cutoff, verified directly. -/
lemma initial_range (n : ℕ) (hl : 10 ^ 9 < n) (hu : n ≤ 10 ^ 9 + 100) :
    0 < OeisA185150.a n := by
  by_cases h0 : n ≤ 1000000010
  · exact block_0 n (by omega) h0
  by_cases h10 : n ≤ 1000000020
  · exact block_10 n (by omega) h10
  by_cases h20 : n ≤ 1000000030
  · exact block_20 n (by omega) h20
  by_cases h30 : n ≤ 1000000040
  · exact block_30 n (by omega) h30
  by_cases h40 : n ≤ 1000000050
  · exact block_40 n (by omega) h40
  by_cases h50 : n ≤ 1000000060
  · exact block_50 n (by omega) h50
  by_cases h60 : n ≤ 1000000070
  · exact block_60 n (by omega) h60
  by_cases h70 : n ≤ 1000000080
  · exact block_70 n (by omega) h70
  by_cases h80 : n ≤ 1000000090
  · exact block_80 n (by omega) h80
  exact block_90 n (by omega) hu


theorem main : H1 → H2 → H3 → OMA.R_OeisA185150_conjecture_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  by_cases hu : n ≤ 10 ^ 9 + 100
  · exact initial_range n hn hu
  have ht := Nat.lt_of_not_ge hu
  by_contra! h
  have he := quantitative h₁ h₂ h₃ n ht
  rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at he
  exact (Nat.not_lt_zero _) he

end OMA.R_OeisA185150_conjecture_R1_H2_R2
