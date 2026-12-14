import OMAReductions.R_mo_496898_R1
import Mathlib

/-!
# Reduction mo-496898.R1.H1.R1: prime-tuple input plus combinatorial reconstruction

The step `H1` of `reductions/mo-496898.R1.lean` is the prescribed-set form of Tao and
Ziegler's prime-producing chain (Tao–Ziegler 2023, Proposition 5.1), applied there to
factorials: every strictly monotone `f` omitting a residue class modulo every prime
admits a strictly monotone `h` whose initial segments `(f (h 0), …, f (h k))` can all
be shifted to primes by a common shift `s`, arbitrarily large.

The step splits into the two inputs any prime-tuple machine consumes:

* `H1` is the **tuple form of Polignac's conjecture** — famous, independent and
  published (for `k = 1` it is exactly Polignac 1849: two primes at a fixed positive
  difference; the general shift-admissible-tuple form is the input of Maynard–Tao and
  Green–Tao–Ziegler): every shift-admissible finite tuple of naturals
  `(∀ p prime, ∃ c mod p with p ∤ v i + c for all i)` takes prime values
  `v i + s` for arbitrarily large `s`. It is strictly stronger than the step in the
  tuple variable (it covers every tuple, not just the segments `f ∘ h`) and says
  nothing about constructing `h`.
* `H2` is the **combinatorial reconstruction**: from an admissible `f` it produces the
  strictly monotone `h` making every initial segment `(f (h 0), …, f (h k))`
  shift-admissible, by the merged `H2`'s factorial mechanism (choose each column to
  keep the preceding sums off a residue, then a later factorial divisible by every
  column to date). It contains no primality at all, hence is strictly weaker than the
  step.

`main` assembles the two: `H2` supplies `h` and the per-`k` admissibility of its
initial segments; `H1` turns each admissible segment, reindexed as a `Fin (k + 1)`
tuple, into the required common shift. The bridging work is the index conversion
between `i ≤ k` and `Fin (k + 1)` and feeding the segments through `H1`.
-/

namespace OMA.R_mo_496898_R1_H1_R1

/-- The tuple form of Polignac's conjecture: every shift-admissible finite tuple takes
simultaneously prime values at arbitrarily large common shifts. -/
def H1 : Prop := ∀ k : ℕ, ∀ v : Fin (k + 1) → ℕ,
  (∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ i : Fin (k + 1), (v i + c.val) % p ≠ 0) →
    ∀ B : ℕ, ∃ s : ℕ, B < s ∧ ∀ i : Fin (k + 1), Nat.Prime (v i + s)

/-- The combinatorial reconstruction: an admissible strictly monotone `f` admits a
strictly monotone `h` whose initial segments are all shift-admissible. -/
def H2 : Prop := ∀ f : ℕ → ℕ, StrictMono f →
  (∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ n : ℕ, f n % p ≠ c.val) →
  ∃ h : ℕ → ℕ, StrictMono h ∧
    ∀ k : ℕ, ∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ i ≤ k, (f (h i) + c.val) % p ≠ 0

theorem main : H1 → H2 → OMA.R_mo_496898_R1.H1 := by
  intro hprime hbuild f hf adm
  obtain ⟨h, mh, hT⟩ := hbuild f hf adm
  refine ⟨h, mh, ?_⟩
  intro k B
  have hstep := hprime k (fun i => f (h i.val))
  obtain ⟨s, hsB, hsP⟩ := hstep (fun p hp => by
    obtain ⟨c, hc⟩ := hT k p hp
    refine ⟨c, fun i => hc i.val ?_⟩
    have := Fin.isLt i
    omega) B
  exact ⟨s, hsB, fun i hi => hsP ⟨i, by omega⟩⟩

end OMA.R_mo_496898_R1_H1_R1