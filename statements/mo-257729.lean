import Mathlib

namespace OMA.S_mo_257729

/-- The type of countable ordinals `α < ω₁`. -/
abbrev CountableOrd := { α : Ordinal.{0} // α < (Cardinal.aleph 1).ord }

/-- A subset `C` of a partial order `P` is a club if it is unbounded (cofinal)
    and closed under least upper bounds of countable monotone sequences. -/
def IsClub {P : Type} [PartialOrder P] (C : Set P) : Prop :=
  (∀ p : P, ∃ c ∈ C, p ≤ c) ∧
  (∀ (f : ℕ → P) (x : P), Monotone f → (∀ n, f n ∈ C) → IsLUB (Set.range f) x → x ∈ C)

/-- A strategy `S : List P → P` for Player 1 in the increasing-sequence game on `P`
    is winning for `A : Set P` if every play `y : ℕ → P` respecting `S` whose
    least upper bound exists has its least upper bound in `A`. -/
def IsWinningStrategy {P : Type} [PartialOrder P] (A : Set P) (S : List P → P) : Prop :=
  ∀ (y : ℕ → P) (z : P),
    (∀ n, S (List.ofFn (fun i : Fin n => y i)) ≤ y n) →
    IsLUB (Set.range y) z →
    z ∈ A

/-- Core club-game theorem from the answer to MathOverflow 257729:
    if a partial order `P` has a closed cofinal subset of order type `ω₁`
    and Player 1 has a winning strategy for `A ⊆ P` in the increasing-sequence game,
    then `A` contains a club subset of `P`. -/
theorem main :
    ∀ (P : Type) [PartialOrder P]
      (e : CountableOrd → P)
      (_he_mono : StrictMono e)
      (_he_cofinal : ∀ p : P, ∃ α : CountableOrd, p ≤ e α)
      (_he_cont : ∀ (s : ℕ → CountableOrd) (α : CountableOrd),
        StrictMono s → IsLUB (Set.range s) α →
        IsLUB (Set.range (fun n => e (s n))) (e α))
      (A : Set P) (S : List P → P),
      IsWinningStrategy A S →
      ∃ C : Set P, C ⊆ A ∧ IsClub C := by
  sorry

end OMA.S_mo_257729
