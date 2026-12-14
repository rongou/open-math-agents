import OMAStatements.S_wp_erdos_conjecture_on_arithmetic_progressions

-- Reduction wp-erdos-conjecture-on-arithmetic-progressions.R2 of Erdős conjecture on arithmetic progressions
-- Credit: @bigdegenenergy

/-!
# Erdős conjecture on arithmetic progressions: piecewise syndetic vs. syndetic-gaps split

We decompose the Erdős conjecture on arithmetic progressions according to the additive gap
structure of the set `A ⊆ ℕ`:

* `H1` (**piecewise syndetic special case**, unconditionally provable via the Hales–Jewett /
  finitary van der Waerden theorem): `A` has bounded gaps `< M` across arbitrarily long intervals
  `[N, N + L)`, i.e., `∃ M > 0, ∀ L, ∃ N, ∀ n < L, ∃ r < M, N + n + r ∈ A`. This strictly
  contains all syndetic (bounded-gap) sets as well as sets with arbitrarily long thick or
  bounded-gap dyadic blocks whose reciprocal sum diverges.
* `H2` (**complementary syndetic-gaps open remainder** for `k ≥ 3`): for every gap bound `M > 0`,
  `M`-element gaps disjoint from `A` occur syndetically with some positive window `L > 0`
  (`∀ M > 0, ∃ L > 0, ∀ N, ∃ n < L, ∀ r < M, N + n + r ∉ A`). Sparse divergent-reciprocal sets
  with unbounded gaps—such as the primes `ℙ`, by the Chinese Remainder Theorem—belong to `H2`.

In this reduction file we establish the exact quantifier duality between piecewise syndeticity
and syndetically occurring `M`-gaps (extracting positivity `0 < L` of the syndetic window), handle
all degenerate lengths `k < 3` unconditionally from divergence of the reciprocal sum, and combine
`H1` and `H2` to obtain the full conjecture.
-/

namespace OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2

/-- Special case of the Erdős conjecture for piecewise syndetic sets: if a set `A` of positive
integers with divergent reciprocal sum has bounded gaps `< M` on arbitrarily long intervals
`[N, N + L)`, then `A` contains nonconstant arithmetic progressions of every length `k`. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    (∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, ∃ N : ℕ, ∀ n < L, ∃ r < M, N + n + r ∈ A) →
      ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Complementary open case for sets whose `M`-gaps occur syndetically for every `M > 0`,
restricted to nondegenerate progression lengths `k ≥ 3`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    (∀ M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ n < L, ∀ r < M, N + n + r ∉ A) →
      ∀ k : ℕ, 3 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Structural dichotomy: every set `A ⊆ ℕ` either is piecewise syndetic or has syndetically
occurring `M`-gaps (with positive window `L > 0`) for every `M > 0`. -/
lemma piecewiseSyndetic_or_syndeticGaps (A : Set ℕ) :
    (∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, ∃ N : ℕ, ∀ n < L, ∃ r < M, N + n + r ∈ A) ∨
      (∀ M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ n < L, ∀ r < M, N + n + r ∉ A) := by
  by_cases h : ∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, ∃ N : ℕ, ∀ n < L, ∃ r < M, N + n + r ∈ A
  · exact Or.inl h
  · right
    intro M hM
    push_neg at h
    obtain ⟨L, hL⟩ := h M hM
    have hLpos : 0 < L := by
      obtain ⟨n, hn, _⟩ := hL 0
      omega
    exact ⟨L, hLpos, hL⟩

/-- A set of naturals whose reciprocal sum is not summable must be infinite. -/
lemma infinite_of_not_summable (A : Set ℕ) (h : ¬ Summable (fun a : A => (a.val : ℝ)⁻¹)) :
    A.Infinite := by
  intro hfin
  haveI : Finite A := Set.finite_coe_iff.mpr hfin
  exact h Summable.of_finite

/-- Every infinite set of naturals contains nonconstant progressions of every length `k < 3`. -/
lemma progression_of_lt_three (A : Set ℕ) (hinf : A.Infinite) (k : ℕ) (hk : k < 3) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
  obtain ⟨a, ha⟩ := hinf.nonempty
  obtain ⟨b, hb, hab⟩ := hinf.exists_gt a
  refine ⟨a, b - a, by omega, fun i => ?_⟩
  have hi : i.val = 0 ∨ i.val = 1 := by
    have := i.isLt
    omega
  rcases hi with h0 | h1
  · rw [h0]
    simpa using ha
  · rw [h1]
    have hsum : a + 1 * (b - a) = b := by omega
    rw [hsum]
    exact hb

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_erdos_conjecture_on_arithmetic_progressions.main := by
  intro h1 h2 A h0 hns k
  rcases piecewiseSyndetic_or_syndeticGaps A with hps | hgaps
  · exact h1 A h0 hns hps k
  · rcases Nat.lt_or_ge k 3 with hk | hk
    · exact progression_of_lt_three A (infinite_of_not_summable A hns) k hk
    · exact h2 A h0 hns hgaps k hk

end OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2
