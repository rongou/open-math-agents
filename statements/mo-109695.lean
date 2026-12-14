import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Counterexample: inverse-limit sheaf of an ω₁-tree having level of size 2^{ℵ₀} ≥ ℵ₁

Source: https://mathoverflow.net/questions/109695

Without inaccessibility, the inverse-limit sheaf `F*` associated to a `κ`-tree `T*` need not have
levels of size `< κ`. Following Nate's counterexample for `κ = ω₁`:
Let `T*` be the tree of `0`-`1`-valued functions on ordinals `α < ω₁` consisting of all functions
`α → Bool` for finite `α < ω` and only the constant-`false` function for `ω ≤ α < ω₁`.
1. `T*` is closed under restriction, every level `α < ω₁` is nonempty, and every level `α < ω₁`
   has cardinality strictly less than `ℵ₁` (so `T*` is an `ω₁`-tree).
2. The inverse-limit sheaf `F*(ω) = lim_{β < ω} T*(β)` at level `ω < ω₁` has cardinality
   `2^{ℵ₀} ≥ ℵ₁`.

Credit: @yhay81
-/

namespace OMA.S_mo_109695

/-- Level `α` of Nate's `ω₁`-tree `T*`: all functions `Iio α → Bool` for `α < ω`, and only the
constant-`false` function for `ω ≤ α`. -/
def TLevel (α : Ordinal.{0}) : Set (Set.Iio α → Bool) :=
  {f | Ordinal.omega0 ≤ α → ∀ x, f x = false}

/-- The inverse limit `F*(ω) = lim_{β < ω} T*(β)` of the tree `T*` at level `ω`. -/
def InvLimitAtOmega : Type 1 :=
  {s : ∀ β : Set.Iio Ordinal.omega0.{0}, TLevel β.1 //
    ∀ (β₁ β₂ : Set.Iio Ordinal.omega0.{0}) (h : β₁.1 ≤ β₂.1) (x : Set.Iio β₁.1),
      (s β₂).1 ⟨x.1, lt_of_lt_of_le x.2 h⟩ = (s β₁).1 x}

theorem main :
    (∀ (α β : Ordinal.{0}) (h : β ≤ α) (f : Set.Iio α → Bool),
      f ∈ TLevel α → (fun x : Set.Iio β => f ⟨x.1, lt_of_lt_of_le x.2 h⟩) ∈ TLevel β) ∧
    (∀ α : Ordinal.{0}, α < (Order.succ Cardinal.aleph0.{0}).ord →
      (TLevel α).Nonempty ∧ Cardinal.mk (TLevel α) < Order.succ Cardinal.aleph0.{1}) ∧
    (Cardinal.mk InvLimitAtOmega = 2 ^ Cardinal.aleph0.{1} ∧
      Order.succ Cardinal.aleph0.{1} ≤ Cardinal.mk InvLimitAtOmega) := by
  sorry

end OMA.S_mo_109695
