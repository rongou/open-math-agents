import OMAStatements.S_oeis_a392244

-- Reduction oeis-a392244.R1 of A392244: Number of primes of the form b^2 + (b+1)^2 for b <= 10^n.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A392244: the ratio limit split into its two one-sided halves

`main` claims `a n / c n → 2`, where `a n` counts the primes of the shape `b ^ 2 + (b + 1) ^ 2`
and `c n` the primes of the shape `b ^ 2 + 1`, both for `b ≤ 10 ^ n`. The prediction comes from the
Bateman–Horn heuristic applied to the two irreducible quadratic forms; the two prime divisors of
`b ^ 2 + (b + 1) ^ 2` in the Gaussian integers are what produce the factor `2`.

All the substance of the conjecture sits in the two one-sided estimates below. They are
independent: a lower bound for the ratio says nothing about an upper bound. Once both hold the
limit is an epsilon squeeze, which is what `main` does, using only `b = 1`, whose companion value
`1 ^ 2 + 1 = 2` is prime, to keep the denominator positive.
-/

namespace OMA.R_oeis_a392244_R1

open OMA.S_oeis_a392244
open Filter

/-- Lower half of the asymptotic: eventually `a n ≥ (2 - ε) * c n`. This is the direction that
needs a lower-bound sieve for the primes `b ^ 2 + (b + 1) ^ 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (2 - ε) * (c n : ℝ) ≤ (a n : ℝ)

/-- Upper half of the asymptotic: eventually `a n ≤ (2 + ε) * c n`. This is the direction that
needs an upper-bound sieve for the same primes. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (2 + ε) * (c n : ℝ)

/-- The value `b = 1` contributes to `c n` for every `n`, so the denominator is never zero. -/
lemma one_le_c (n : ℕ) : 1 ≤ c n := by
  have hmem : 1 ∈ (Finset.Icc 1 (10 ^ n)).filter (fun b : ℕ => (b ^ 2 + 1).Prime) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
    · exact Nat.one_le_pow n 10 (by norm_num)
    · norm_num
  have hpos : 0 < c n := Finset.card_pos.mpr ⟨1, hmem⟩
  omega

/-- Two one-sided bounds give the ratio limit: the epsilon squeeze. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392244.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  set e : ℝ := min (ε / 2) 1 with he
  have he0 : 0 < e := lt_min hε2 one_pos
  have he2 : e ≤ ε / 2 := min_le_left _ _
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (h1 e he0)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (h2 e he0)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hl : (2 - e) * (c n : ℝ) ≤ (a n : ℝ) := hN1 n (le_trans (le_max_left _ _) hn)
  have hu : (a n : ℝ) ≤ (2 + e) * (c n : ℝ) := hN2 n (le_trans (le_max_right _ _) hn)
  have hc : (0 : ℝ) < (c n : ℝ) := by
    have h := one_le_c n
    have hpos : (0 : ℕ) < c n := by omega
    exact_mod_cast hpos
  have hle : (2 - ε / 2) ≤ 2 - e := by linarith
  have hge : (2 + e) ≤ 2 + ε / 2 := by linarith
  have lower : 2 - ε / 2 ≤ (a n : ℝ) / (c n : ℝ) := by
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hle (le_of_lt hc)]
  have upper : (a n : ℝ) / (c n : ℝ) ≤ 2 + ε / 2 := by
    rw [div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hge (le_of_lt hc)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_oeis_a392244_R1
