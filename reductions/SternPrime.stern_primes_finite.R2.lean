import FormalConjectures.Wikipedia.SternPrime

-- Reduction SternPrime.stern_primes_finite.R2 of Stern Primes — stern primes finite
-- Splits the finiteness of Stern primes via the von Mangoldt weighted count of representations
-- q = n + 2 * b^2 (1 ≤ b, 2 * b^2 < q) at threshold √q / log q, separating the total
-- prime-power representation lower bound (H1) from the proper prime-power upper bound (H2).

namespace OMA.R_SternPrime_stern_primes_finite_R2

open Filter

/-- Lower bound on the von Mangoldt weighted count of representations `q = n + 2 * b ^ 2`
(`1 ≤ b`, `2 * b ^ 2 < q`) for all sufficiently large primes `q`. The threshold
`√q / log q` safely absorbs the Hardy–Littlewood singular-series dip `≍ √q / log log q`. -/
def H1 : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime →
    Real.sqrt (q : ℝ) / Real.log (q : ℝ) ≤
      ∑ b ∈ (Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q),
        ArithmeticFunction.vonMangoldt (q - 2 * b ^ 2)

/-- Upper bound on the non-prime (proper prime-power) contribution to the von Mangoldt sum
over `q - 2 * b ^ 2` (`1 ≤ b`, `2 * b ^ 2 < q`) for all sufficiently large primes `q`.
Provable via unique representation in `ℤ[√-2]` for `k = 2` (`≤ (1/2) log q`) and `p < q^(1/3)`
for `k ≥ 3` (`O(q^(1/3) log q)`). -/
def H2 : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime →
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q ∧ ¬(q - 2 * b ^ 2).Prime),
        ArithmeticFunction.vonMangoldt (q - 2 * b ^ 2) <
      Real.sqrt (q : ℝ) / Real.log (q : ℝ)

theorem main : H1 → H2 → type_of% @SternPrime.stern_primes_finite := by
  intro h1 h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine (Set.finite_Iio N).subset fun q hq => ?_
  change q < N
  by_contra hlt
  have hge : N ≤ q := Nat.le_of_not_lt hlt
  obtain ⟨hlow, hhigh⟩ := hN q hge
  have hlow' := hlow hq.1
  have hhigh' := hhigh hq.1
  have hsplit :
      ∑ b ∈ ((Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q)).filter
          (fun b => (q - 2 * b ^ 2).Prime),
        ArithmeticFunction.vonMangoldt (q - 2 * b ^ 2) +
      ∑ b ∈ ((Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q)).filter
          (fun b => ¬(q - 2 * b ^ 2).Prime),
        ArithmeticFunction.vonMangoldt (q - 2 * b ^ 2) =
      ∑ b ∈ (Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q),
        ArithmeticFunction.vonMangoldt (q - 2 * b ^ 2) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hpos :
      0 < ∑ b ∈ (Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime),
        ArithmeticFunction.vonMangoldt (q - 2 * b ^ 2) := by
    linarith
  have hne :
      ((Finset.Icc 1 q).filter (fun b => 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨b, hb⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Icc] at hb
  exact hq.2 ⟨q - 2 * b ^ 2, b, hb.2.2, hb.1.1, by omega⟩

end OMA.R_SternPrime_stern_primes_finite_R2
