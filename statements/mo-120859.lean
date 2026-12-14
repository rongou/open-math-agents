import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Topological group structure and based-loop splitting of the continuous loop group

Source: https://mathoverflow.net/questions/120859 (question body introducing the continuous
loop group `L_c G = C(S¹, G)` as a topological group, in contrast with the smooth loop group
`LG`).
Credit: @yhay81

For a topological group `G`, let `L_c G := C(Circle, G)` be the space of continuous loops
in `G` equipped with pointwise multiplication and the compact-open topology. We state that:
1. `C(Circle, G)` is a topological group (`IsTopologicalGroup C(Circle, G)`);
2. Evaluation at the basepoint `1 : Circle` defines a continuous surjective group homomorphism
   `evalOne : C(Circle, G) →* G`;
3. Every continuous loop `γ : C(Circle, G)` factors uniquely as `γ = ContinuousMap.const Circle g * ω`
   with `g : G` and `ω : C(Circle, G)` a based loop (`ω 1 = 1`).

Not stated here: whether the universal central extension of the smooth loop group `LG` extends
to a topological group central extension of `L_c G` (the question's open inquiry).
-/

namespace OMA.S_mo_120859

/-- Evaluation at the basepoint `1 : Circle` on the continuous loop group `C(Circle, G)`. -/
noncomputable def evalOne (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    C(Circle, G) →* G where
  toFun γ := γ 1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsTopologicalGroup C(Circle, G) ∧
      Continuous (evalOne G) ∧
      Function.Surjective (evalOne G) ∧
      (∀ γ : C(Circle, G),
        ∃! p : G × {ω : C(Circle, G) // ω 1 = 1},
          γ = ContinuousMap.const Circle p.1 * p.2.1) := by
  sorry

end OMA.S_mo_120859
