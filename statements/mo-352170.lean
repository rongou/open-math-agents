import Mathlib.Data.Set.Basic

/-!
# Vacuously winning Banach-Mazur quasistrategy on a pruned chainless poset

Source: https://mathoverflow.net/questions/352170
Credit: @yhay81

The question studies determinacy and quasistrategies for Banach-Mazur games
in `ZF + ¬DC`. As noted in the comments, if `T` is a nonempty pruned partial
order (`∀ t, ∃ s, t < s`) with no infinite strictly increasing chain
(`¬ ∃ f : ℕ → T, StrictMono f`, which exists under `ZF + ¬DC`), equipped with
the upper-set (Alexandrov) topology whose nonempty open sets are nonempty
upward-closed subsets of `T`, then the quasistrategy `Q` that responds to any
nonempty open set `U` with the principal cone `↑s = {x | s ≤ x}` above any
non-minimal element `s ∈ U` (i.e. `∃ t ∈ U, t < s`) is:
1. Nonempty-valued on every nonempty open set `U`, with every permitted move
   a nonempty open subset of `U`.
2. Such that NO infinite play consistent with `Q` exists for Player I (playing
   at odd moves `2k + 1`) and NO infinite play consistent with `Q` exists for
   Player II (playing at even moves `2k + 2`), because any such play yields a
   strictly increasing chain `ℕ → T`.
3. Consequently, for every payoff set `A : Set T`, `Q` is vacuously a winning
   quasistrategy for both Player I and Player II.
-/

namespace OMA.S_mo_352170

/-- Upward-closed sets (open sets in the Alexandrov upper-set topology). -/
def IsAlexOpen {T : Type} [PartialOrder T] (U : Set T) : Prop :=
  ∀ x ∈ U, ∀ y : T, x ≤ y → y ∈ U

/-- The principal upper cone `{x | s ≤ x}` above `s`. -/
def cone {T : Type} [PartialOrder T] (s : T) : Set T :=
  {x : T | s ≤ x}

/-- The quasistrategy permitting cones `cone s` above elements `s ∈ U` that are
strictly above some element `t ∈ U`. -/
def nonMinConeQ {T : Type} [PartialOrder T] (U : Set T) : Set (Set T) :=
  {V : Set T | ∃ s ∈ U, (∃ t ∈ U, t < s) ∧ V = cone s}

/-- A valid infinite play of the Banach-Mazur game on the Alexandrov topology:
a nested sequence of nonempty open sets. -/
def IsValidPlay {T : Type} [PartialOrder T] (U : ℕ → Set T) : Prop :=
  (∀ n : ℕ, IsAlexOpen (U n) ∧ (U n).Nonempty) ∧
  (∀ n : ℕ, U (n + 1) ⊆ U n)

theorem main :
    ∀ (T : Type) [PartialOrder T] (_hPruned : ∀ t : T, ∃ s : T, t < s)
      (_hNoChain : ¬ ∃ f : ℕ → T, StrictMono f),
      (∀ U : Set T, IsAlexOpen U → U.Nonempty →
        (nonMinConeQ U).Nonempty ∧
        ∀ V ∈ nonMinConeQ U, IsAlexOpen V ∧ V.Nonempty ∧ V ⊆ U) ∧
      (∀ U : ℕ → Set T, IsValidPlay U →
        ¬ (∀ k : ℕ, U (2 * k + 1) ∈ nonMinConeQ (U (2 * k)))) ∧
      (∀ U : ℕ → Set T, IsValidPlay U →
        ¬ (∀ k : ℕ, U (2 * k + 2) ∈ nonMinConeQ (U (2 * k + 1)))) := by
  sorry

end OMA.S_mo_352170
