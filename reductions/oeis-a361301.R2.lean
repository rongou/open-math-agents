import OMAStatements.S_oeis_a361301
import Mathlib

-- Reduction oeis-a361301.R2 of A361301: For the odd number 2n + 1, the least primitive practical number r such that 2n + 1 = r + p where p is prime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a361301: an explicit family of primitive practical summands

`n = 1` is `3 = 1 + 2` (and `1` is primitive practical); this case is done in `main`.
For `n ≥ 2` we only use summands `m = 2^a * r` with `a ≥ 1`, `r` odd squarefree and

* Stewart's chain condition: every prime `q ∣ r` satisfies
  `q ≤ σ(2^a * ∏_{s ∣ r prime, s < q} s) + 1`;
* if `a ≥ 2`: `r > 1` and every prime factor of `r` exceeds `2^a`.

Primitivity of such `m` is proved in `main`: `2` is the only prime whose square can divide `m`,
and `2^(a-1) * r` is not practical, since `2^a` is not a sum of distinct divisors of it
(its divisors below `2^a` are `1, 2, …, 2^(a-1)`, summing to `2^a - 1`).

* `H1` (structural, Stewart/Sierpinski sufficiency for this family, no primes in `n`):
  every such `2^a * r` is practical.
* `H2` (additive core, decidable, mentions neither `IsPractical` nor `IsPrimitivePractical`):
  every `2n + 1` with `n ≥ 2` is `2^a * r + p` with `p` prime and `(a, r)` as above.

The family contains `2, 6, 20, 28, 30, 42, 66, 78, 88, 104, 140, 210, …` (summands `≡ 1, 2 mod 3`
such as `20, 28, 88, 104` are needed, since squarefree practical numbers `> 2` are divisible by `6`).
Numerically (C sieve): `H2` holds for every `2n + 1 ≤ 10^9`; the largest least summand needed
there is `m = 21488` (at `2n + 1 = 283157875`).
-/

namespace OMA.R_oeis_a361301_R2

open OMA.S_oeis_a361301

def H1 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → Odd r → Squarefree r →
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) →
    IsPractical (2 ^ a * r)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    2 * n + 1 = 2 ^ a * r + p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361301.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨1, 2, ⟨⟨Nat.one_pos, fun k hk1 hk2 => ⟨{1}, ?_, ?_⟩⟩, ?_⟩, Nat.prime_two, rfl⟩
    · simp
    · have : k = 1 := by omega
      simp [this]
    · intro p hp hdvd
      have : p ^ 2 = 1 := Nat.dvd_one.1 hdvd
      have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
      omega
  · obtain ⟨p, a, r, hp, ha, hro, hsq, hbig, hchain, hsum⟩ := h2 n hge
    -- `2^(a-1) * r` is not practical when `a ≥ 2` and all prime factors of `r` exceed `2^a`.
    have hhalf : ∀ a r : ℕ, 2 ≤ a → 1 < r → Odd r →
        (∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) → ¬ IsPractical (2 ^ (a - 1) * r) := by
      intro a r ha hr1 hro hbig
      rintro ⟨_, h⟩
      have hr3 : 2 ≤ r := hr1
      have hk : 2 ^ a ≤ 2 ^ (a - 1) * r := by
        have : 2 ^ a = 2 ^ (a - 1) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; exact Nat.mul_le_mul_left _ hr3
      obtain ⟨s, hs, hsum⟩ := h (2 ^ a) Nat.one_le_two_pow hk
      have hsub : s ⊆ (Finset.range a).image (fun i => 2 ^ i) := by
        intro d hd
        have hdd : d ∣ 2 ^ (a - 1) * r := (Nat.mem_divisors.1 (hs hd)).1
        have hdle : d ≤ 2 ^ a := by
          rw [← hsum]; exact Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
        have hcop : Nat.Coprime d r := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hg
          obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
          have hqr : q ∣ r := hqd.trans (Nat.gcd_dvd_right d r)
          have hqd' : q ∣ d := hqd.trans (Nat.gcd_dvd_left d r)
          have hd0 : 0 < d := Nat.pos_of_mem_divisors (hs hd)
          have := Nat.le_of_dvd hd0 hqd'
          have := hbig q hq hqr
          omega
        have h2 : d ∣ 2 ^ (a - 1) := hcop.dvd_of_dvd_mul_right hdd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_range.2 (by omega), rfl⟩
      have hle := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
      rw [Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective le_rfl h)] at hle
      have hgeom : ∑ i ∈ Finset.range a, 2 ^ i = 2 ^ a - 1 := by
        have := Nat.geomSum_eq (le_refl 2) a
        simpa using this
      rw [hsum, hgeom] at hle
      have : 0 < 2 ^ a := by positivity
      omega
    have hprim : ∀ q : ℕ, q.Prime → q ^ 2 ∣ 2 ^ a * r → ¬ IsPractical (2 ^ a * r / q) := by
      intro q hq hdvd
      by_cases hq2 : q = 2
      · subst hq2
        have ha2 : 2 ≤ a := by
          by_contra hlt
          have ha1 : a = 1 := by omega
          subst ha1
          obtain ⟨k, rfl⟩ := hro
          obtain ⟨c, hc⟩ := hdvd
          omega
        obtain ⟨hr1, hb⟩ := hbig ha2
        have : 2 ^ a * r / 2 = 2 ^ (a - 1) * r := by
          have : 2 ^ a = 2 ^ (a - 1) * 2 := by
            rw [← pow_succ]; congr 1; omega
          rw [this, mul_comm (2 ^ (a - 1)) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [this]
        exact hhalf a r ha2 hr1 hro hb
      · exfalso
        have hcop : Nat.Coprime (q ^ 2) (2 ^ a) := by
          apply Nat.Coprime.pow
          exact (Nat.coprime_primes hq Nat.prime_two).2 hq2
        have hqr : q ^ 2 ∣ r := hcop.dvd_of_dvd_mul_left hdvd
        have := hsq q (by rw [← pow_two]; exact hqr)
        exact hq.one_lt.ne' (Nat.isUnit_iff.1 this)
    exact ⟨2 ^ a * r, p, ⟨h1 a r ha hro hsq hchain, hprim⟩, hp, hsum⟩

end OMA.R_oeis_a361301_R2
