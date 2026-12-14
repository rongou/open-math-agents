import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# "Somewhat connected" spaces or algebras

Source: https://mathoverflow.net/questions/374627. The question body defines: a compact
Hausdorff space is *somewhat connected* if it has an open dense subset `U` which has a
connected Hausdorff compactification. In the comments (LSpice asks for an example of a space
that is not somewhat connected) the asker writes that `ℕ ∪ {∞}` is not somewhat connected,
since its only open dense subset is `ℕ`, which consists of isolated points; nobody proves it
in the thread (the question has no answer). That comment claim is the statement here.
Credit: @yhay81

Conventions. `ℕ ∪ {∞}` is Mathlib's one-point compactification `OnePoint ℕ` of the discrete
space `ℕ`. A Hausdorff compactification of `U` is a compact Hausdorff space `K` with an
embedding `e : U → K` whose range is dense; connected means `ConnectedSpace K` (in particular
nonempty). Compactifications are taken in `Type`.

Not stated here: the question's main question (whether the spatial tensor product of two
SC C*-algebras is SC), the K-theory remark, and the asker's guess about
`{0} ∪ {1/n : n ≥ 1}`.
-/

namespace OMA.S_mo_374627

/-- `X` is somewhat connected: some open dense `U ⊆ X` has a connected Hausdorff
compactification. -/
def SomewhatConnected (X : Type) [TopologicalSpace X] : Prop :=
  ∃ U : Set X, IsOpen U ∧ Dense U ∧
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (_ : ConnectedSpace K) (e : U → K), Topology.IsEmbedding e ∧ DenseRange e

/-- The comment claim: `ℕ ∪ {∞}` is not somewhat connected. -/
theorem main : ¬ SomewhatConnected (OnePoint ℕ) := by
  sorry

end OMA.S_mo_374627
