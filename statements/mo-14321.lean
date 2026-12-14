import Mathlib

/-!
# When the de Rham image is the graph of a bijection

https://mathoverflow.net/questions/14321/when-derham-curve-is-bijection

Use all binary addresses for the image. The depth n approximation is the union of
the images of the square under all words of length n. For contractions the
intersection of these approximations is exactly the de Rham image: a point in
every approximation belongs to a nested sequence of word images by finite
branching, and their diameters tend to zero.

Each coordinate must cover the unit interval at every depth. In each coordinate,
for every positive tolerance there must be a depth at which points with equal
values in that coordinate are closer than the tolerance.
-/

namespace OMA.S_mo_14321

abbrev Square := WithLp 2 (unitInterval × unitInterval)

def stage (d₀ d₁ : Square → Square) : ℕ → Set Square
  | 0 => Set.univ
  | n + 1 => d₀ '' stage d₀ d₁ n ∪ d₁ '' stage d₀ d₁ n

def deRhamImage (d₀ d₁ : Square → Square) : Set Square :=
  ⋂ n, stage d₀ d₁ n

def UniqueFibers (s : Set Square) (p : Square → unitInterval) : Prop :=
  ∀ t, ∃! x, x ∈ s ∧ p x = t

def StageCriterion (s : ℕ → Set Square) (p : Square → unitInterval) : Prop :=
  (∀ n t, ∃ x ∈ s n, p x = t) ∧
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ x ∈ s n, ∀ y ∈ s n, p x = p y → dist x y < ε

theorem main :
    ∀ (d₀ d₁ : Square → Square) (k₀ k₁ : NNReal),
      ContractingWith k₀ d₀ → ContractingWith k₁ d₁ →
      ((UniqueFibers (deRhamImage d₀ d₁) WithLp.fst ∧
        UniqueFibers (deRhamImage d₀ d₁) WithLp.snd) ↔
      (StageCriterion (stage d₀ d₁) WithLp.fst ∧
        StageCriterion (stage d₀ d₁) WithLp.snd)) := by
  sorry

end OMA.S_mo_14321
