import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Instances.Complex

/-!
# Continuous maps into the Riemann sphere with nowhere-dense pole set and extremally disconnected spaces

Source: https://mathoverflow.net/questions/473987 (question body).
The question considers an extremally disconnected space `X` and the space `C^+(X)` of
continuous functions `f : X → ℂ ∪ {∞}` (the one-point compactification of `ℂ`) such that
`f⁻¹({∞})` is nowhere dense.

Conventions:
* `ℂ ∪ {∞}` is represented by `OnePoint ℂ`.
* Nowhere-dense means `interior (closure S) = ∅`.
* We prove:
  (1) for any topological space `X` and continuous `f : X → OnePoint ℂ` with `f ⁻¹' {∞}`
      nowhere dense, the finite locus `f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ)` is open and
      dense in `X`;
  (2) a topological space `X` is extremally disconnected (`ExtremallyDisconnected X`) iff the
      closures of any two disjoint open subsets of `X` are disjoint.

Credit: @yhay81

Not stated here: Boolean-valued models `V^𝔹`, Stone spaces `St(𝔹)`, the correspondence with
`𝔹`-names for complex numbers, or the Riemann hypothesis.
-/

namespace OMA.S_mo_473987

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (f : X → OnePoint ℂ),
      Continuous f →
      interior (closure (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ)))) = ∅ →
      IsOpen (f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ)) ∧
        Dense (f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ))) ∧
    (∀ (X : Type) [TopologicalSpace X],
      ExtremallyDisconnected X ↔
        ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → Disjoint (closure U) (closure V)) := by
  sorry

end OMA.S_mo_473987
