import OMAStatements.S_oeis_a242441

-- Reduction oeis-a242441.R1 of A242441: Numbers n such that there are no integer k < sqrt(n) and prime p < n with k^2*p == 1 (mod n).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a242441: the listed range n <= 1848, and the open tail

The target says the numbers `n > 0` with no `k`, `0 < k`, `k^2 < n`, and prime `p < n` such that
`k^2 p ≡ 1 (mod n)` are exactly the 61 listed ones. The largest of them is `1848`. This splits it there.

* `H1` (finite, provable): for `0 < n ≤ 1848`, `n` has no such pair iff it is listed. Since `p < n`, for each `k`
  coprime to `n` the only candidate is `p = (k^2)⁻¹ mod n`. So a non-listed `n` has an explicit witness, and a
  listed `n` needs a check over `k ≤ 42` and the primes below `n`.
* `H2` (the open tail): every `n > 1848` has such a pair. This is the conjecture of the entry (checked to 10^7 per
  A242425; my own check found no further exception up to 200000).

`main` combines them.
-/

namespace OMA.R_oeis_a242441_R1

/-- Up to `1848`, the numbers without a pair `(k, p)` are exactly the listed ones. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1848 →
    ((¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56, 60, 63,
        70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252, 272, 273, 280,
        312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320, 1715, 1848} : Set ℕ))

/-- Every `n > 1848` has a pair `(k, p)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1848 < n → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242441.main := by
  intro h1 h2
  ext n
  constructor
  · rintro ⟨hn0, hno⟩
    by_cases hle : n ≤ 1848
    · exact (h1 n hn0 hle).1 hno
    · exact absurd (h2 n (by omega)) hno
  · intro hn
    have hb : 0 < n ∧ n ≤ 1848 := by
      have hn' := hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
      omega
    exact ⟨hb.1, (h1 n hb.1 hb.2).2 hn⟩

end OMA.R_oeis_a242441_R1
