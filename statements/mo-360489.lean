import Mathlib

/-!
# Invariant linear forms of the orthogonal group of a quadratic form over 𝔽₂

Source: https://mathoverflow.net/questions/360489 (comment by abx on the question).

The question concerns the monodromy of smooth plane curves of odd degree, whose image is the
stabilizer of a quadratic form `q` on `H¹(X, ℤ/2) ≅ 𝔽₂^{2g}` refining the nondegenerate
intersection form. Asked why the quadratic form preserved by the monodromy is unique, abx
answers in a comment: two such quadratic forms differ by a linear form, and "there is no
nonzero linear form invariant under `O(q)`". This file states that sentence as it is written,
for every `g ≥ 1` and every quadratic form `q` on `𝔽₂^{2g}` with nondegenerate polar form.

Conventions: `𝔽₂^{2g}` is `Fin (2 * g) → ZMod 2`; a quadratic form is Mathlib's
`QuadraticForm (ZMod 2) _`; its polar form `q(x + y) - q(x) - q(y)` is
`QuadraticMap.polarBilin q`; `O(q)` is the type `q.IsometryEquiv q` of linear automorphisms
preserving `q`; a linear form is an element of `Module.Dual (ZMod 2) _`.

Credit: @yhay81

Not stated here: the monodromy question itself, the uniqueness of the form fixed by the
monodromy group, or the case of a fixed Arf invariant or `g ≥ 2`.
-/

namespace OMA.S_mo_360489

/-- abx's claim: for every `g ≥ 1` and every quadratic form on `𝔽₂^{2g}` with nondegenerate
polar form, the only linear form invariant under the orthogonal group is zero. -/
theorem main :
    ∀ (g : ℕ), 0 < g → ∀ Q : QuadraticForm (ZMod 2) (Fin (2 * g) → ZMod 2),
      (QuadraticMap.polarBilin Q).Nondegenerate →
      ∀ l : Module.Dual (ZMod 2) (Fin (2 * g) → ZMod 2),
        (∀ (f : Q.IsometryEquiv Q) (v : Fin (2 * g) → ZMod 2), l (f v) = l v) → l = 0 := by
  sorry

end OMA.S_mo_360489
