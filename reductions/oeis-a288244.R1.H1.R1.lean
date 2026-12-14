import OMAReductions.R_oeis_a288244_R1

-- Reduction oeis-a288244.R1.H1.R1 of step oeis-a288244.R1.H1
-- Credit: @RAMPKORV
--
-- Exact sieve certificate: for k > 325850 and prime(k+3) < 10^8, the ratio
-- D/q is > 1/2 only at the eleven listed indices.  The reduction isolates the
-- finite eleven-index check from the gap-table bound on the complement.

namespace OMA.R_oeis_a288244_R1_H1_R1

open OMA.S_oeis_a288244

/-- Finite certificate on the eleven exceptional indices. -/
def H1 : Prop :=
  ∀ k ∈ ({331503, 436610, 415067, 597309, 381993, 1319943, 474027, 491235, 566212,
      536651, 515908} : Finset ℕ),
    (prime (k+3) - prime k) * (prime (k+3) - prime (k+1)) *
      (prime (k+3) - prime (k+2)) < prime (k+3)

/-- Gap-table bound on the complement: `2D <= q` for all other indices. -/
def H2 : Prop :=
  ∀ k : ℕ, 325850 < k → prime (k+3) < 10^8 →
    k ∉ ({331503, 436610, 415067, 597309, 381993, 1319943, 474027, 491235, 566212,
      536651, 515908} : Finset ℕ) →
    2 * ((prime (k+3) - prime k) * (prime (k+3) - prime (k+1)) *
      (prime (k+3) - prime (k+2))) ≤ prime (k+3)

theorem main : H1 → H2 → OMA.R_oeis_a288244_R1.H1 := by
  intro h1 h2 k hk hq
  by_cases hmem : k ∈ ({331503, 436610, 415067, 597309, 381993, 1319943, 474027,
      491235, 566212, 536651, 515908} : Finset ℕ)
  · exact h1 k hmem
  · have h := h2 k hk hq hmem
    have hqpos : 0 < prime (k+3) := (OMA.R_oeis_a288244_R1.prime_is_prime (k+3)).pos
    omega

end OMA.R_oeis_a288244_R1_H1_R1
