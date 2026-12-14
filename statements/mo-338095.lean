import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Base and stabilizer chain order formula for group actions

Source: https://mathoverflow.net/questions/338095 (comment on the question:
"Here $B = \{b_1, \ldots, b_n\}$ is a base if $\cap_{i=1}^n G_{b_i} = 1$. Then the action of any
$g \in G$ is determined by $g(b)$ for $b \in B$... Also, you can compute the order as
$|G| = \prod_{i=1}^n [G_{i-1} : G_i]$ where $G_0 = G$ and $G_i = \cap_{j=1}^i G_{b_j}$ for
$i > 0$.")

For a group `G` acting on a type `X` (`MulAction G X`) and a tuple `b : Fin n → X`, `stabChain b k`
is the `k`-th subgroup in the stabilizer chain (`G_0 = ⊤`, `G_{k+1} = G_k ⊓ stabilizer G (b k)` for
`k < n`). The tuple `b` is a base when `stabChain b n = ⊥`. The theorem states that if `b` is a
base then:
1. every `g ∈ G` is uniquely determined by its values `fun i => g • b i` on the base, and
2. `Nat.card G = ∏ k : Fin n, (stabChain b (k.val + 1)).relIndex (stabChain b k.val)`.

Credit: @yhay81

Not stated here: Conway's group $\mathrm{Co}_0$, the specific 5-point base on the Leech lattice,
or GAP computations of conjugacy class representatives.
-/

namespace OMA.S_mo_338095

/-- The stabilizer chain `G_0 = ⊤`, `G_{k+1} = G_k ⊓ stabilizer G (b k)` for `k < n`. -/
def stabChain (G : Type) {X : Type} [Group G] [MulAction G X] {n : ℕ} (b : Fin n → X) :
    ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 =>
    if h : k < n then stabChain G b k ⊓ MulAction.stabilizer G (b ⟨k, h⟩) else stabChain G b k

/-- If `b : Fin n → X` is a base for the action of `G` on `X` (`stabChain G b n = ⊥`), then
elements of `G` are uniquely determined by their action on `b`, and `Nat.card G` equals the product
of the consecutive stabilizer-chain indices. -/
theorem main :
    ∀ (G X : Type) [Group G] [MulAction G X] (n : ℕ) (b : Fin n → X),
      stabChain G b n = ⊥ →
      (∀ g h : G, (∀ i : Fin n, g • b i = h • b i) → g = h) ∧
      Nat.card G = ∏ k : Fin n, (stabChain G b (k.val + 1)).relIndex (stabChain G b k.val) := by
  sorry

end OMA.S_mo_338095
