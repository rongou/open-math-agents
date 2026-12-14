import OMAReductions.R_oeis_a067730_R1

-- Reduction oeis-a067730.R1.H1.R2 of step oeis-a067730.R1.H1
-- Credit: @hafidh561

/-!
# A067730, step H1: the finite range is discharged

The step asks that `sigma 1 (n - 1) + sigma 1 (n + 1) != sigma 1 (2 * n)` for every even
`n > 470` with `4 <= (n - 1).primeFactors.card`.

Here we prove, with no hypothesis, the claim for every even `n <= 4998` together with
`470 < n` (this is the kernel-checked table `finite` below, 2264 values). The remaining cases
are split by the number of distinct prime factors of `n - 1`:

* `H1`: exactly four distinct prime factors,
* `H2`: at least five distinct prime factors.

Each hypothesis is a strict restriction of the step (smaller range, extra assumption), so the
step follows from them.
-/

namespace OMA.R_oeis_a067730_R1_H1_R2

open ArithmeticFunction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The step on the finite range `472 <= n <= 4998`; a kernel checked table. -/
lemma finite (i : Fin 2264) :
    4 ≤ (471 + 2 * i.val).primeFactors.card →
    sigma 1 (471 + 2 * i.val) + sigma 1 (473 + 2 * i.val) ≠
      sigma 1 (2 * (472 + 2 * i.val)) := by
  revert i
  decide +kernel

/-- The step for `n > 4998` when `n - 1` has exactly four distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, 4998 < n → Even n → (n - 1).primeFactors.card = 4 →
  sigma 1 (n - 1) + sigma 1 (n + 1) ≠ sigma 1 (2 * n)

/-- The step for `n > 4998` when `n - 1` has at least five distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, 4998 < n → Even n → 5 ≤ (n - 1).primeFactors.card →
  sigma 1 (n - 1) + sigma 1 (n + 1) ≠ sigma 1 (2 * n)

theorem main : H1 → H2 → OMA.R_oeis_a067730_R1.H1 := by
  intro h1 h2 n hn he hc heq
  by_cases hle : n ≤ 4998
  · obtain ⟨u, rfl⟩ := he
    have hu : 236 ≤ u := by omega
    have h1' : 471 + 2 * (u - 236) = u + u - 1 := by omega
    have h2' : 473 + 2 * (u - 236) = u + u + 1 := by omega
    have h3' : 2 * (472 + 2 * (u - 236)) = 2 * (u + u) := by omega
    have hcard : 4 ≤ (471 + 2 * (u - 236)).primeFactors.card := by rw [h1']; exact hc
    have hfin := finite ⟨u - 236, by omega⟩ hcard
    exact hfin (by rw [h1', h2', h3']; exact heq)
  · push Not at hle
    rcases Nat.lt_or_ge (n - 1).primeFactors.card 5 with h | h
    · exact h1 n hle he (by omega) heq
    · exact h2 n hle he h heq

end OMA.R_oeis_a067730_R1_H1_R2
