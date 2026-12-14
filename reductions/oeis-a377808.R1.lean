import OMAStatements.S_oeis_a377808

/-!
# oeis-a377808: closed forms for the two block sums

Both sums in the statement have closed forms: `∑ i ∈ Icc 1 N, i = N * (N + 1) / 2` and, for
`N ≤ p`, `∑ i ∈ Ioc N p, i = (p - N) * (p + N + 1) / 2`.

H1 is these two identities, which are provable. H2 is what is left of the conjecture once they
are known: infinitely many primes `p` have some `0 < N < p` with
`φ (N * (N + 1) / 2) = φ ((p - N) * (p + N + 1) / 2)`. The sums drop out and only a question
about totients of two explicit products remains.
-/

namespace OMA.R_oeis_a377808_R1

/-- The two block sums have closed forms. -/
def H1 : Prop :=
  ∀ N p : ℕ, N ≤ p →
    ∑ i ∈ Finset.Icc 1 N, i = N * (N + 1) / 2 ∧
      ∑ i ∈ Finset.Ioc N p, i = (p - N) * (p + N + 1) / 2

/-- Infinitely many primes `p` admit `0 < N < p` with equal totients of the closed forms. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ N : ℕ, 0 < N ∧ N < p ∧
    Nat.totient (N * (N + 1) / 2) = Nat.totient ((p - N) * (p + N + 1) / 2)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377808.main := by
  intro h1 h2
  refine Set.Infinite.mono ?_ h2
  intro p hp'
  obtain ⟨hp, N, hN0, hNp, heq⟩ := hp'
  obtain ⟨hs1, hs2⟩ := h1 N p hNp.le
  refine Set.mem_setOf.mpr ⟨hp, N, hN0, hNp, ?_⟩
  rw [hs1, hs2]
  exact heq

end OMA.R_oeis_a377808_R1
