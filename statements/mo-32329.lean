import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Ring.Parity

/-! # MSO-definability of even cardinality via alternating partitions
Source: https://mathoverflow.net/questions/32329 (question body, fourth paragraph)

The question observes that adding an even-cardinality predicate `E(X)` to WS1S
adds no expressive power, because `|X|` is even if and only if `X` can be
partitioned into two disjoint subsets `X₁, X₂` that alternate along the linear
order on `X`, starting in `X₁` and ending in `X₂`.

We formalize this equivalence for any finite set `S : Finset ℕ` using its
strictly increasing enumeration `e := S.orderEmbOfFin rfl : Fin S.card ↪o ℕ`:
`Even S.card` holds if and only if there exist disjoint `S₁, S₂ : Finset ℕ`
with `S₁ ∪ S₂ = S` such that whenever `0 < S.card`, the first element `e 0`
belongs to `S₁`, the last element `e (S.card - 1)` belongs to `S₂`, and
consecutive elements alternate between `S₁` and `S₂`.

Credit: @yhay81

Not stated: formal syntax/semantics of MSO and WS1S, or characterizations of
additional relations preserving `MSO = WS1S`.
-/
namespace OMA.S_mo_32329

theorem main :
    ∀ (S : Finset ℕ),
      let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
      Even S.card ↔
        ∃ (S₁ S₂ : Finset ℕ),
          Disjoint S₁ S₂ ∧
          S₁ ∪ S₂ = S ∧
          (∀ h : 0 < S.card, e ⟨0, h⟩ ∈ S₁) ∧
          (∀ h : 0 < S.card, e ⟨S.card - 1, Nat.sub_lt h Nat.one_pos⟩ ∈ S₂) ∧
          (∀ (i : ℕ) (h : i + 1 < S.card),
            e ⟨i, Nat.lt_of_succ_lt h⟩ ∈ S₁ ↔ e ⟨i + 1, h⟩ ∈ S₂) := by
  sorry

end OMA.S_mo_32329
