import Mathlib.Data.Nat.Basic

/-! # Rosser-style strong provability in PA + ¬Con(PA)
Source: https://mathoverflow.net/questions/451709
Credit: @yhay81

The question considers an inconsistent extension `PA + ¬Con(PA)` in which
explosion gives an internal proof code for every sentence (`∀ s, ∃ x, Proof x s`),
and defines Rosser-style strong provability of a sentence `s` as having a proof
code strictly smaller than every proof code of its negation:
`StrongProv Proof neg s ↔ ∃ x, Proof x s ∧ ∀ y, Proof y (neg s) → x < y`.

We formalize the three foundational properties stated in the question for any
proof relation `Proof : ℕ → S → Prop` and involutive negation `neg : S → S`:
1. Strict consistency: no sentence `s` has both `s` and `neg s` strongly
   provable.
2. Totality under explosion: if every sentence has a proof code and no single
   code proves both `s` and `neg s`, then for every sentence `s`, either `s` or
   `neg s` is strongly provable.
3. Standard-proof preservation: if `s` has a proof code below a threshold `c`
   and every proof of `neg s` has code at least `c`, then `s` is strongly
   provable.
-/

namespace OMA.S_mo_451709

/-- Rosser-style strong provability: `s` has a proof code strictly smaller than
every proof code of `neg s`. -/
def StrongProv {S : Type*} (Proof : ℕ → S → Prop) (neg : S → S) (s : S) : Prop :=
  ∃ x : ℕ, Proof x s ∧ ∀ y : ℕ, Proof y (neg s) → x < y

theorem main :
    ∀ {S : Type*} (Proof : ℕ → S → Prop) (neg : S → S),
      (∀ s : S, neg (neg s) = s) →
      (∀ s : S, ¬ (StrongProv Proof neg s ∧ StrongProv Proof neg (neg s))) ∧
      ((∀ s : S, ∃ x : ℕ, Proof x s) →
       (∀ (x : ℕ) (s : S), ¬ (Proof x s ∧ Proof x (neg s))) →
       ∀ s : S, StrongProv Proof neg s ∨ StrongProv Proof neg (neg s)) ∧
      (∀ (s : S) (c : ℕ),
        (∃ x : ℕ, x < c ∧ Proof x s) →
        (∀ y : ℕ, Proof y (neg s) → c ≤ y) →
        StrongProv Proof neg s) := by
  sorry

end OMA.S_mo_451709
