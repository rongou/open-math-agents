import OMAStatements.S_oeis_a337332

-- Reduction oeis-a337332.R1 of A337332 (Z.-W. Sun, Aug 2020): the four conjectures for
-- a(n) = sum_k C(n,k) C(n+k,k) C(2k,k) C(2n-2k,n-k) (-8)^(n-k).
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Conjecture 2 of the statement says: for n > 0 the sum S(n) = sum_{k<n} (-1)^k (4k+1) 48^(n-1-k) a(k) equals
-- n * m with m a positive integer. It splits into the divisibility n | S(n) and the positivity of S(n).
-- Divisibility is local: n | S(n) as soon as p^r | S(n) whenever p is prime and p^r | n
-- (Nat.dvd_iff_prime_pow_dvd_dvd). H1 is exactly this local claim, for all primes (the intended proof is a
-- localised Laurent-polynomial certificate for the CM K3 surface G = 0, L = 8(1+t)(1+V)^2/V - (1+t)^2(1+U)^2/(tU),
-- G = L - 48, with (-1)^k a(k) = CT(L^k), checked by kernel arithmetic).
-- H2 is the positivity of S(n). H3 collects the remaining parts of the statement verbatim: the series for 1/pi
-- and the two congruences modulo p and p^2.

namespace OMA.R_oeis_a337332_R1

open OMA.S_oeis_a337332

/-- Divisibility of the sum of Conjecture 2 at every prime power dividing n. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * a k

/-- Positivity of the sum of Conjecture 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    0 < ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * a k

/-- The series for 1/pi and the congruences of Conjectures 3 and 4, exactly as in the statement. -/
def H3 : Prop :=
  Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (4 * (k : ℝ) + 1) * (a k : ℝ) / (-48 : ℝ) ^ k)
      Filter.atTop (nhds (Real.sqrt (72 + 42 * Real.sqrt 3) / Real.pi)) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      (p : ℤ) ∣ T p ∧
        (T p / p) ^ 2 ≡ (14 * jacobiSym 3 p - jacobiSym p 3 - 12) * 48 ^ (2 * (p - 1))
          [ZMOD p]) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      (p % 4 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 4 * y ^ 2 →
        U p ≡ (4 * x ^ 2 - 2 * p) * (-48) ^ (p - 1) [ZMOD (p : ℤ) ^ 2]) ∧
      (p % 4 = 3 → U p ≡ 0 [ZMOD (p : ℤ) ^ 2]))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a337332.main := by
  intro h1 h2 h3
  refine ⟨h3.1, fun n hn => ?_, h3.2.1, h3.2.2⟩
  set S : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (4 * k + 1) * 48 ^ (n - 1 - k) * a k with hS
  have hpos : 0 < S := h2 n hn
  have hdvd : (n : ℤ) ∣ S := by
    rw [Int.natCast_dvd]
    refine (Nat.dvd_iff_prime_pow_dvd_dvd S.natAbs n).2 (fun p r hp hr => ?_)
    have h := h1 p n r hp hn hr
    have h' : (((p ^ r : ℕ)) : ℤ) ∣ S := by exact_mod_cast h
    exact Int.natCast_dvd.mp h'
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m, ?_, hm⟩
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [hm] at hpos
  by_contra hle
  push_neg at hle
  have : (n : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn'.le hle
  linarith

end OMA.R_oeis_a337332_R1
