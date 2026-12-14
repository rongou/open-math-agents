import OMAStatements.S_oeis_a078587

-- Reduction oeis-a078587.R1 of A078587: Largest prime p such that p<n and 2n-p is also prime.
-- Credit: @kjeisy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a078587_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Ordinary binary Goldbach, allowing the two primes to coincide. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Only for prime midpoints: find a nonzero shift making the difference
of squares an almost-prime with at most two factors, counted with multiplicity. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n.Prime →
  ∃ k : ℕ, 0 < k ∧ k + 2 ≤ n ∧ Ω (n ^ 2 - k ^ 2) ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078587.main := by
  intro goldbach shifted n hn
  have existsPair : ∃ p : ℕ, p < n ∧ p.Prime ∧ (2 * n - p).Prime := by
    by_cases prime : n.Prime
    · obtain ⟨k, hk, hkn, hΩ⟩ := shifted n hn prime
      have hleft : 1 < n - k := by omega
      have hright : 1 < n + k := by omega
      have factor : n ^ 2 - k ^ 2 = (n - k) * (n + k) := by
        zify [show k ≤ n by omega, Nat.pow_le_pow_left (show k ≤ n by omega) 2]
        ring
      rw [factor, cardFactors_mul (by omega) (by omega)] at hΩ
      have hl := cardFactors_pos_iff_one_lt.mpr hleft
      have hr := cardFactors_pos_iff_one_lt.mpr hright
      refine ⟨n - k, by omega, cardFactors_eq_one_iff_prime.mp (by omega), ?_⟩
      rw [show 2 * n - (n - k) = n + k by omega]
      exact cardFactors_eq_one_iff_prime.mp (by omega)
    · obtain ⟨p, q, hp, hq, hsum⟩ := goldbach n hn
      have hne : p ≠ n := fun h => prime (h ▸ hp)
      by_cases h : p < n
      · exact ⟨p, h, hp, (show 2 * n - p = q by omega) ▸ hq⟩
      · exact ⟨q, by omega, hq, (show 2 * n - q = p by omega) ▸ hp⟩
  let pairs := (Finset.range n).filter fun p => p.Prime ∧ (2 * n - p).Prime
  obtain ⟨p, hpn, hp⟩ := existsPair
  have nonempty : pairs.Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp⟩⟩
  obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp (pairs.max'_mem nonempty)
  exact ⟨pairs.max' nonempty, Finset.mem_range.mp hm, hl, hr,
    fun q hq h₁ h₂ => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, h₁, h₂⟩)⟩

end OMA.R_oeis_a078587_R1
