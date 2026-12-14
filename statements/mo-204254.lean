import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card

/-!
# Graph Ramsey arrowing monotonicity and K_6 → (K_3, K_3)

Source: https://mathoverflow.net/questions/204254 (question body).
The question defines the graph Ramsey arrowing relation `F → (G, H)`: every 2-coloring of the
edges of `F` with red and blue contains either a red copy of `G` or a blue copy of `H`, and
notes the specialization to complete graphs (Ramsey numbers).

Conventions:
* A red-blue edge coloring of a simple graph `F : SimpleGraph V` is represented by the
  subgraph `red : SimpleGraph V` of red edges (`red ≤ F`), with blue edges being edges of `F`
  not in `red`.
* `Arrows F G H` asserts that for every `red ≤ F`, there is either an injective homomorphism
  `G → red` or an injective homomorphism `H → F \ red`.
* We prove:
  (1) monotonicity in `F`: `F₁ ≤ F₂ → Arrows F₁ G H → Arrows F₂ G H`;
  (2) the classical Ramsey arrowing `K_6 → (K_3, K_3)` (`Arrows ⊤ ⊤ ⊤` on `Fin 6`, `Fin 3`).

Credit: @yhay81

Not stated here: strong arrowing (induced subgraphs), `coNP`/`Π_2^p`-completeness, or the
question's open query on the computational complexity of determining exact Ramsey numbers.
-/

namespace OMA.S_mo_204254

/-- Graph Ramsey arrowing `F → (G, H)`: every red-blue edge 2-coloring of `F` contains a red
copy of `G` or a blue copy of `H`. -/
def Arrows {V W₁ W₂ : Type} (F : SimpleGraph V) (G : SimpleGraph W₁) (H : SimpleGraph W₂) : Prop :=
  ∀ red : SimpleGraph V, red ≤ F →
    (∃ f : W₁ ↪ V, ∀ u v : W₁, G.Adj u v → red.Adj (f u) (f v)) ∨
    (∃ f : W₂ ↪ V, ∀ u v : W₂, H.Adj u v → F.Adj (f u) (f v) ∧ ¬ red.Adj (f u) (f v))

theorem main :
    (∀ (V W₁ W₂ : Type) (F₁ F₂ : SimpleGraph V) (G : SimpleGraph W₁) (H : SimpleGraph W₂),
      F₁ ≤ F₂ → Arrows F₁ G H → Arrows F₂ G H) ∧
    Arrows (⊤ : SimpleGraph (Fin 6)) (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  sorry

end OMA.S_mo_204254
