import FormalConjectures.ErdosProblems.«78»

-- Reduction Erdos78.erdos_78.variants.strongly_explicit.R3 of Erdős Problem 78 (strongly explicit)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` `Nat.log 2` & `Finset`-Clique Reduction of Erdős Problem 78 (`strongly_explicit`)

Eliminates `Real.log`, `Nat.ceil`, `Erdos78.NoHomogeneousSet`, `SimpleGraph.CliqueFree`, and `Gᶜ`
from `Erdos78.erdos_78.variants.strongly_explicit`:
1. `H1`: **Monotonicity, `Nat.log 2` Ceiling Bound & `Finset`-Homogeneity Bridge** —
   (a) `NoHomogeneousSet G m` is upward-monotone in `m` on `SimpleGraph (Fin n)`.
   (b) For all `K ≥ 1` and `n ≥ 1`, `K * Nat.log 2 n ≤ ⌈((K : ℝ) / Real.log 2) * Real.log n⌉₊`.
   (c) Combinatorial `Finset (Fin n)` criterion for `NoHomogeneousSet (stronglyExplicitGraph adj n) m`.
2. `H2`: **Pure-`ℕ` Strongly Explicit Ramsey Core** at threshold `K * Nat.log 2 n`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R3

open Filter Real ComplexityTheory SimpleGraph Finset

/-- Structural bridge eliminating `Real.log`, `Nat.ceil`, `NoHomogeneousSet`, and `CliqueFree`. -/
def H1 : Prop :=
  (∀ {n : ℕ} (G : SimpleGraph (Fin n)) {m m' : ℕ},
    Erdos78.NoHomogeneousSet G m → m ≤ m' → Erdos78.NoHomogeneousSet G m') ∧
  (∀ K n : ℕ, 1 ≤ K → 1 ≤ n →
    K * Nat.log 2 n ≤ ⌈((K : ℝ) / Real.log 2) * Real.log (n : ℝ)⌉₊) ∧
  (∀ (adj : ℕ × ℕ × ℕ → Bool) (n m : ℕ),
    (∀ S : Finset (Fin n), S.card = m →
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ adj (n, u.val, v.val) = false ∧ adj (n, v.val, u.val) = false) ∧
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (adj (n, u.val, v.val) = true ∨ adj (n, v.val, u.val) = true))) →
    Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) m)

/-- Pure-`ℕ` strongly-explicit Ramsey core with threshold `K * Nat.log 2 n`. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N₀ : ℕ,
    ∀ n ≥ N₀, ∀ S : Finset (Fin n), S.card = K * Nat.log 2 n →
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ adj (n, u.val, v.val) = false ∧ adj (n, v.val, u.val) = false) ∧
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (adj (n, u.val, v.val) = true ∨ adj (n, v.val, u.val) = true))

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78.variants.strongly_explicit := by
  rintro ⟨hmono, hlog, hcomb⟩ ⟨K, hK, adj, hpoly, N₀, hN₀⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / Real.log 2, by positivity, adj, hpoly,
    eventually_atTop.mpr ⟨max N₀ 1, fun n hn => ?_⟩⟩
  have hno := hcomb adj n (K * Nat.log 2 n) (hN₀ n (le_trans (le_max_left _ _) hn))
  exact hmono _ hno (hlog K n hK (le_trans (le_max_right _ _) hn))

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R3
