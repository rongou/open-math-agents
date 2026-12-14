import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Nat

/-!
# Player 2 has a winning strategy for meager payoff sets in the Banach-Mazur game

Source: https://mathoverflow.net/questions/435832 (question body on the unanswered question).
Credit: @yhay81

The question defines the Banach–Mazur game on Baire space $\omega^\omega$ (`ℕ → ℕ`), where
players 1 and 2 alternately play nonempty finite strings of natural numbers and player 1 wins
if and only if the resulting infinite concatenation lies in a payoff set $A \subseteq \omega^\omega$.
This statement formalizes the foundational theorem for this game: if $A$ is meager (contained
in a countable union of nowhere dense sets, i.e. sets $N_n$ with
`interior (closure (N n)) = ∅` in the product topology on `ℕ → ℕ`), then player 2 has a winning
strategy ensuring that the infinite play avoids $A$.

Not stated here: the projective hierarchy $\Sigma^1_n$-$\mathsf{BM}$ or reverse mathematics
over $\mathsf{RCA}_0$.
-/

namespace OMA.S_mo_435832

/-- The accumulated finite prefix after `n` full rounds of the Banach–Mazur game where player 1
plays `p` and player 2 follows strategy `σ`. -/
def playPrefix (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      let s := playPrefix p σ n ++ (p n).1
      s ++ (σ n s).1

/-- The infinite sequence in `ℕ → ℕ` produced by concatenating all moves of a play. -/
def playOutcome (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) (k : ℕ) : ℕ :=
  (playPrefix p σ (k + 1)).getD k 0

/-- If `A ⊆ ℕ → ℕ` is meager (covered by a countable family of nowhere dense sets in the
product topology), then player 2 has a winning strategy in the Banach–Mazur game for `A`. -/
theorem main :
    ∀ A : Set (ℕ → ℕ),
      (∃ N : ℕ → Set (ℕ → ℕ), (∀ n, interior (closure (N n)) = ∅) ∧ A ⊆ ⋃ n, N n) →
        ∃ σ : ℕ → List ℕ → {l : List ℕ // l ≠ [] },
          ∀ p : ℕ → {l : List ℕ // l ≠ [] }, playOutcome p σ ∉ A := by
  sorry

end OMA.S_mo_435832
