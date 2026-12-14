import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tensor product of objectwise weak homotopy equivalences of M-spaces

Source: https://mathoverflow.net/questions/458760 (question body, first paragraph).
Credit: @yhay81

The question introduces the category `M` whose objects are strictly positive real numbers `L > 0`
and whose morphism space `M(L, L')` is the space of continuous nondecreasing surjective maps
`[0, L] → [0, L']`. Here `Reparam L L'` models `M(L, L')` as maps `Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L'`
that are `Continuous`, `Monotone`, and `Function.Surjective`. We state the basic categorical and
convexity properties of these morphism spaces:
1. `id` lies in `Reparam L L` for every `L > 0`.
2. `Reparam` is closed under composition.
3. `Reparam L L'` is nonempty for all `L, L' > 0` (witnessed by linear rescaling).
4. `Reparam L L'` is closed under convex combinations `(1 - s) * f t + s * g t` for `s ∈ [0, 1]`.

Not stated here: the main question concerning tensor products of objectwise weak homotopy
equivalences of quasicofibrant `M`-spaces.
-/

namespace OMA.S_mo_458760

/-- The space `M(L, L')` of continuous, nondecreasing, surjective maps `[0, L] → [0, L']`. -/
def Reparam (L L' : ℝ) (f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L') : Prop :=
  Continuous f ∧ Monotone f ∧ Function.Surjective f

theorem main :
    (∀ L : ℝ, 0 < L → Reparam L L id) ∧
    (∀ L L' L'' : ℝ, 0 < L → 0 < L' → 0 < L'' →
      ∀ (f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L')
        (g : Set.Icc (0 : ℝ) L' → Set.Icc (0 : ℝ) L''),
        Reparam L L' f → Reparam L' L'' g → Reparam L L'' (g ∘ f)) ∧
    (∀ L L' : ℝ, 0 < L → 0 < L' →
      ∃ f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L', Reparam L L' f) ∧
    (∀ L L' : ℝ, 0 < L → 0 < L' →
      ∀ (f g : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L'),
        Reparam L L' f → Reparam L L' g →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          ∃ h : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L',
            Reparam L L' h ∧
            ∀ t : Set.Icc (0 : ℝ) L, (h t : ℝ) = (1 - s) * (f t : ℝ) + s * (g t : ℝ)) := by
  sorry

end OMA.S_mo_458760
