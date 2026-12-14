import OMAStatements.S_erdos_271

/-!
# Erdős Problem 271, reduction R1

Credit: @bigdegenenergy

Split by the starting value `n` of the Stanley sequence `A(n) = S(0, n)`.

* H1 (classical, provable now): for `n = 1` the greedy sequence consists of the integers whose
  base-3 expansion has no digit 2; `a k` is the binary expansion of `k` read in base 3, so
  `a k ≍ k ^ (log₂ 3)` (indeed `k^(log₂3)/2 ≤ a k ≤ k^(log₂3)` for `k ≥ 1`).
* H2 (open remainder): every `n ≥ 2` satisfies the Odlyzko–Stanley dichotomy.

Combination: given `n ≥ 1`, either `n = 1` (use H1, left disjunct) or `n ≥ 2` (use H2).
-/

namespace OMA.R_erdos_271_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_erdos_271.IsStanleySeq 1 a →
    (fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℕ → ℕ, OMA.S_erdos_271.IsStanleySeq n a →
    ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) ∨
    ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ 2 / Real.log k)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_271.main := by
  intro h1 h2 n hn a ha
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    exact Or.inl (h1 a ha)
  · exact h2 n h a ha

end OMA.R_erdos_271_R1
