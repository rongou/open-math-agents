import FormalConjectures.ErdosProblems.«276»
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Finite prime-factor levels and the least sum of initial seeds

At level k, the avoidance condition tests every positive integer having at most k
distinct prime factors. The integer being tested can be arbitrarily large. H1
asserts that each level is attained. H2 asks if their minimum seed heights are
uniformly bounded. Each bounded height leaves finitely many pairs of seeds, and
two initial seeds determine the entire recurrence.

The reverse implication is direct: a solution at all levels bounds their
minima by the sum of its own first two terms.
-/

-- Finite-stage proof and fixed-parameter numerical certificate are recorded in
-- the official research notes #993093 and #993032 on Erdős problem 276.

namespace OMA.R_Erdos276_erdos_276_R2

/-- Arbitrarily high finite prime-factor levels are attained by all-composite sequences. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ a : ℕ → ℕ, (∀ n, a (n+2) = a (n+1) + a n) ∧
    (∀ n, (a n).Composite) ∧
    ∀ m > 1, m.primeFactors.card ≤ k → ∃ n, Nat.gcd m (a n) = 1

/-- The minimum necessary sum of the two initial terms stays bounded across all levels.
Natural-number infima give height zero on empty levels. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, sInf {h : ℕ | ∃ a : ℕ → ℕ, a 0 + a 1 = h ∧
    (∀ n, a (n+2) = a (n+1) + a n) ∧ (∀ n, (a n).Composite) ∧
    ∀ m > 1, m.primeFactors.card ≤ k → ∃ n, Nat.gcd m (a n) = 1} ≤ B

private theorem determined_by_seeds {a b : ℕ → ℕ}
    (ha : ∀ n, a (n+2) = a (n+1) + a n) (hb : ∀ n, b (n+2) = b (n+1) + b n)
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₁
  | more n h h' => rw [ha n, hb n, h, h']

/-- Any unrestricted witness provides both finite-level feasibility and uniform height. -/
theorem levels_of_solution {a : ℕ → ℕ} (ha : Erdos276.IsLucasSequence a)
    (hc : ∀ n, (a n).Composite) (havoid : ∀ m > 1, ∃ n, Nat.gcd m (a n) = 1) : H1 ∧ H2 := by
  refine ⟨fun _ => ⟨a, ha, hc, fun m hm _ => havoid m hm⟩, a 0 + a 1, ?_⟩
  intro k
  exact Nat.sInf_le ⟨a, rfl, ha, hc, fun m hm _ => havoid m hm⟩

theorem main : H1 → H2 → type_of% @Erdos276.erdos_276 := by
  classical
  intro h₁ h₂
  obtain ⟨B, hB⟩ := h₂
  let good (k : ℕ) (a : ℕ → ℕ) := (∀ n, a (n+2) = a (n+1) + a n) ∧
    (∀ n, (a n).Composite) ∧ ∀ m > 1, m.primeFactors.card ≤ k → ∃ n, Nat.gcd m (a n) = 1
  let heights (k : ℕ) := {h : ℕ | ∃ a : ℕ → ℕ, a 0 + a 1 = h ∧ good k a}
  have chooseBounded (k : ℕ) : ∃ a, good k a ∧ a 0 + a 1 ≤ B := by
    obtain ⟨a, ha⟩ := h₁ k
    have hne : (heights k).Nonempty := ⟨a 0 + a 1, a, rfl, ha⟩
    obtain ⟨b, hsum, hb⟩ := Nat.sInf_mem hne
    exact ⟨b, hb, hsum.trans_le (hB k)⟩
  choose a ha hsum using chooseBounded
  let seeds (k : ℕ) : Fin (B+1) × Fin (B+1) :=
    (⟨a k 0, by have := hsum k; omega⟩, ⟨a k 1, by have := hsum k; omega⟩)
  obtain ⟨c, hc⟩ : ∃ c, ∃ᶠ k in Filter.atTop, seeds k = c :=
    Filter.frequently_exists.1 ((Filter.Eventually.of_forall (fun k => ⟨seeds k, rfl⟩)).frequently)
  obtain ⟨b, _, hb⟩ := Filter.frequently_atTop.1 hc 0
  refine ⟨a b, (ha b).1, (ha b).2.1, ?_⟩
  intro m hm
  obtain ⟨k, hlevel, hk⟩ := Filter.frequently_atTop.1 hc m.primeFactors.card
  have heq : seeds k = seeds b := hk.trans hb.symm
  have hab : a k = a b := determined_by_seeds (ha k).1 (ha b).1
    (congrArg (fun x : Fin (B+1) × Fin (B+1) => x.1.val) heq)
    (congrArg (fun x : Fin (B+1) × Fin (B+1) => x.2.val) heq)
  exact hab ▸ (ha k).2.2 m hm hlevel

end OMA.R_Erdos276_erdos_276_R2
