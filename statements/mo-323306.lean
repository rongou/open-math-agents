import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Horofunction embedding of a metric space into 1-Lipschitz functions

Source: https://mathoverflow.net/questions/323306 (question body)

The question introduces the horofunction map `y ↦ β_y` on a pointed metric space `(X, d, w)`,
defined by `β_y(x) = d(x, y) - d(w, y)`, and states that it embeds `X` into the space of
1-Lipschitz functions vanishing at `w`.

We formalize the metric properties of this embedding for any metric space `X` and
basepoint `w : X`:
1. Every `horofunction w y` vanishes at `w` and is 1-Lipschitz (`LipschitzWith 1`).
2. The uniform distance between `horofunction w y` and `horofunction w z` satisfies the
   bi-Lipschitz bounds
   `dist y z ≤ sSup (Set.range fun x => |horofunction w y x - horofunction w z x|) ≤ 2 * dist y z`.
3. In particular, `horofunction w : X → (X → ℝ)` is injective.

Conventions: `MetricSpace`, `dist`, `LipschitzWith`, and `sSup` from Mathlib.

Credit: @yhay81

Not stated: the horofunction compactification `X̄^h`, the horofunction boundary `∂^h X`,
CAT(0) spaces, and nilpotent Lie groups / Heisenberg groups.
-/

namespace OMA.S_mo_323306

/-- The horofunction `β_y(x) = d(x, y) - d(w, y)` associated to basepoint `w` and point `y`. -/
def horofunction {X : Type} [MetricSpace X] (w y : X) (x : X) : ℝ :=
  dist x y - dist w y

theorem main :
    ∀ (X : Type) [MetricSpace X] (w : X),
      (∀ y : X, horofunction w y w = 0 ∧ LipschitzWith 1 (horofunction w y)) ∧
      (∀ y z : X,
        dist y z ≤ sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ∧
        sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ≤ 2 * dist y z) ∧
      Function.Injective (horofunction w) := by
  sorry

end OMA.S_mo_323306
