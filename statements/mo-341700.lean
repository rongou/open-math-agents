import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivation products belong to the cyclic 2-cocycle space `W_K`

Source: https://mathoverflow.net/questions/341700 (comment 2 on the question).
Credit: @yhay81

In analyzing the Lie algebra cohomology `H^2(g ⊗ K)` of a loop algebra, a comment defines
`W_K` as the space of bilinear maps `f : K × K → K` satisfying the cyclic 2-cocycle
identity
`f (a * b) c + f (b * c) a + f (c * a) b = f a (b * c) + f b (c * a) + f c (a * b)`
for all `a, b, c ∈ K`, and asserts that whenever `u, v` are `k`-linear derivations of `K`,
the pairing `(a, b) ↦ u a * v b` belongs to `W_K` (and consequently so does the
alternating pairing `(a, b) ↦ u a * v b - u b * v a`).

Here we formalize this identity for any commutative ring `k`, commutative `k`-algebra `K`,
and any two derivations `u, v : Derivation k K K`.

Not stated here: the main question comparing Lie algebra cohomology of `g ⊗ ℂ((z))` with
singular cohomology of the loop group `LG`, and the comment's continuum-dimension count
for `W_K`.
-/

namespace OMA.S_mo_341700

/-- The cyclic 2-cocycle condition defining `W_K`. -/
def InCyclicCocycleSpace {K : Type} [CommRing K] (f : K → K → K) : Prop :=
  ∀ a b c : K,
    f (a * b) c + f (b * c) a + f (c * a) b =
      f a (b * c) + f b (c * a) + f c (a * b)

theorem main : ∀ (k : Type) [CommRing k] (K : Type) [CommRing K] [Algebra k K]
    (u v : Derivation k K K),
    InCyclicCocycleSpace (fun a b => u a * v b) ∧
    InCyclicCocycleSpace (fun a b => u a * v b - u b * v a) := by
  sorry

end OMA.S_mo_341700
