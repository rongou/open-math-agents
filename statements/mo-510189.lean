import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Is the following newly discovered tiling really non-MLD with Penrose P3?

Source: https://mathoverflow.net/questions/510189

For any tiling whose tile-adjacency graph `G` on a nonempty tile set `V` is connected
and admits a proper 2-coloring (as in even-vertex tilings such as Penrose P3), the set
of proper 2-colorings of `G` has exact cardinality 2: `{c, fun v => !(c v)}`.
Consequently, the forgetful projection `π` from the 2-colored companion tiling space `Ω'`
to the underlying tiling space `Ω` is a 2-to-1 double cover (every fiber has exactly 2
elements) and admits no derivation map `F : Ω → Ω'` satisfying `F (π x) = x` for all
`x ∈ Ω'`, proving that the 2-colored companion tiling is not mutually locally derivable
(MLD) with the original tiling.

Credit: @yhay81
-/

namespace OMA.S_mo_510189

/-- A proper 2-coloring of a simple graph `G`: adjacent vertices receive distinct colors. -/
def IsProper2Coloring {V : Type} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Part 1 (2-to-1 double cover fiber): Every connected simple graph `G` on a nonempty
vertex set `V` admitting a proper 2-coloring `c` has exactly two proper 2-colorings,
namely `c` and its global flip `fun v => !(c v)`.
Part 2 (Non-MLD): For any nonempty tiling space `Ω` whose tilings have nonempty connected
2-colorable adjacency graphs, the forgetful projection `π : Ω' → Ω` from the 2-colored
tiling space is surjective with every fiber of size 2 and admits no derivation map
`F : Ω → Ω'` satisfying `∀ x, F (π x) = x`. -/
theorem main :
    (∀ (V : Type) (G : SimpleGraph V),
      Nonempty V → G.Connected →
      ∀ c : V → Bool, IsProper2Coloring G c →
        c ≠ (fun v => !(c v)) ∧
        IsProper2Coloring G (fun v => !(c v)) ∧
        ∀ c' : V → Bool, IsProper2Coloring G c' → c' = c ∨ c' = (fun v => !(c v))) ∧
    (∀ (Ω : Type) (V : Ω → Type) (G : ∀ T : Ω, SimpleGraph (V T)),
      Nonempty Ω →
      (∀ T : Ω, Nonempty (V T) ∧ (G T).Connected ∧ ∃ c : V T → Bool, IsProper2Coloring (G T) c) →
      let Ω' := { p : (T : Ω) × (V T → Bool) // IsProper2Coloring (G p.1) p.2 }
      let π : Ω' → Ω := fun x => x.1.1
      (∀ T : Ω, ∃ x₁ x₂ : Ω', x₁ ≠ x₂ ∧ π x₁ = T ∧ π x₂ = T ∧
        ∀ x : Ω', π x = T → x = x₁ ∨ x = x₂) ∧
      ¬ ∃ F : Ω → Ω', ∀ x : Ω', F (π x) = x) := by
  sorry

end OMA.S_mo_510189
