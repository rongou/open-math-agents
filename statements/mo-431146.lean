import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ExtremallyDisconnected

/-!
# Extremal disconnectedness of the Stone–Čech compactification of a discrete space

Source: https://mathoverflow.net/questions/431146 (comments 2 and 5).
In discussing foundations for condensed mathematics, comments 2 and 5 recall that the
Stone–Čech compactification `βX` of a discrete set `X` is extremally disconnected (the
closure of every open subset is open), which makes `βX` a compact projective object in
condensed sets.

Conventions: `X : Type` is equipped with `TopologicalSpace X` and `DiscreteTopology X`.
`StoneCech X` is the Stone–Čech compactification `βX`, and `ExtremallyDisconnected` is
Mathlib's typeclass asserting `∀ U, IsOpen U → IsOpen (closure U)`.

Credit: @yhay81

Not stated: projective resolutions in condensed abelian groups, and the question's main
foundational inquiry on finite-order arithmetic / ETCS vs ZFC.
-/

namespace OMA.S_mo_431146

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [DiscreteTopology X],
      ExtremallyDisconnected (StoneCech X) := by
  sorry

end OMA.S_mo_431146
