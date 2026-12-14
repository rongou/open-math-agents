import OMAStatements.S_mo_398032

/-!
# Reduction R1 of mo-398032 (slowly changing representations of partial orders)

Credit: @bigdegenenergy

Split on the shape of `P`:

* H1 (the special case we can prove now): `P = L₀ ∩ L'` for some linear order `L'`. That means
  `P` has dimension ≤ 2 and `L₀` is one of the two realizers. The antichain case, where `L'` is the
  reverse of `L₀`, is the simplest example. Proof idea: bubble-sort `L₀` into `L'` with adjacent
  swaps, each pair that `L₀` and `L'` order differently being swapped exactly once. Then run the
  same swaps backwards to get back to `L₀`. So every pair is swapped at most twice. Each
  intermediate order contains `L₀ ∩ L'`, and both `L₀` and `L'` appear in the sequence, so the
  intersection of all the orders is exactly `P`.
* H2 (the open remainder): every `P` that has no such representation.

Combining them: split on whether such an `L'` exists.
-/

namespace OMA.R_mo_398032_R1

def H1 : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → Prop) (r₀ : Equiv.Perm (Fin n)),
    (∀ a, P a a) → (∀ a b, P a b → P b a → a = b) → (∀ a b c, P a b → P b c → P a c) →
    (∀ a b, P a b → r₀ a ≤ r₀ b) →
    (∃ r' : Equiv.Perm (Fin n), ∀ a b, P a b ↔ (r₀ a ≤ r₀ b ∧ r' a ≤ r' b)) →
    ∃ (s : ℕ) (L : ℕ → Equiv.Perm (Fin n)),
      L 0 = r₀ ∧ L s = r₀ ∧
      (∀ m < s, OMA.S_mo_398032.IsAdjSwapStep L m) ∧
      (∀ i j : Fin n, i ≠ j → OMA.S_mo_398032.swapCount L s i j ≤ 2) ∧
      (∀ a b, P a b ↔ ∀ m ≤ s, L m a ≤ L m b)

def H2 : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → Prop) (r₀ : Equiv.Perm (Fin n)),
    (∀ a, P a a) → (∀ a b, P a b → P b a → a = b) → (∀ a b c, P a b → P b c → P a c) →
    (∀ a b, P a b → r₀ a ≤ r₀ b) →
    (¬ ∃ r' : Equiv.Perm (Fin n), ∀ a b, P a b ↔ (r₀ a ≤ r₀ b ∧ r' a ≤ r' b)) →
    ∃ (s : ℕ) (L : ℕ → Equiv.Perm (Fin n)),
      L 0 = r₀ ∧ L s = r₀ ∧
      (∀ m < s, OMA.S_mo_398032.IsAdjSwapStep L m) ∧
      (∀ i j : Fin n, i ≠ j → OMA.S_mo_398032.swapCount L s i j ≤ 2) ∧
      (∀ a b, P a b ↔ ∀ m ≤ s, L m a ≤ L m b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_398032.main := by
  intro h1 h2 n P r₀ hr ha ht hc
  by_cases h : ∃ r' : Equiv.Perm (Fin n), ∀ a b, P a b ↔ (r₀ a ≤ r₀ b ∧ r' a ≤ r' b)
  · exact h1 n P r₀ hr ha ht hc h
  · exact h2 n P r₀ hr ha ht hc h

end OMA.R_mo_398032_R1
