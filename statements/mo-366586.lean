import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Étale cohomology and normalization

Source: https://mathoverflow.net/questions/366586

For a finite birational normalization `f : X^{norm} → X` of an irreducible reduced scheme,
the Leray spectral sequence identifies `H^i_{ét}(X, f_*(ℤ/n)) ≅ H^i_{ét}(X^{norm}, ℤ/n)`,
and the short exact sequence `0 → ℤ/n → f_*(ℤ/n) → Q → 0` (where the cokernel `Q` is
supported on the closed locus where the fiber of `f` is disconnected) induces a long exact
sequence in cohomology `⋯ → H^i(X) → H^i(X^{norm}) → H^i(Q) → H^{i+1}(X) → ⋯`.
When `Q` is supported at a single closed point (so `H^j(Q) = 0` for all `j ≥ 1`):
1. For every `i ≥ 2`, the pullback map `H^i(X) → H^i(X^{norm})` is an isomorphism (bijective).
2. At `i = 1`, when `H^0(X) → H^0(X^{norm})` is surjective (as for an irreducible curve),
   `H^1(X) → H^1(X^{norm})` is surjective with kernel isomorphic to `H^0(Q)`; in particular,
   if `H^1(X^{norm}) = 0` and `H^0(Q)` is nontrivial (e.g. a nodal rational curve with
   normalization `ℙ¹`), then `δ₀ : H^0(Q) → H^1(X)` is bijective and `H^1(X)` is nontrivial,
   so `H^1(X) → H^1(X^{norm})` fails to be an isomorphism.

Credit: @yhay81
-/

namespace OMA.S_mo_366586

/-- From the long exact cohomology sequence of `0 → ℤ/n → f_*(ℤ/n) → Q → 0` with
`H^j(Q) = 0` for all `j ≥ 1`:
1. `α i : H^i(X) → H^i(X^{norm})` is bijective for every `i ≥ 2`.
2. If `α 0 : H^0(X) → H^0(X^{norm})` is surjective, then `δ 0 : H^0(Q) → H^1(X)` is
   injective and `α 1 : H^1(X) → H^1(X^{norm})` is surjective with `ker (α 1) = range (δ 0)`.
3. If in addition `H^1(X^{norm})` is trivial and `H^0(Q)` is nontrivial (nodal rational
   curve case), then `δ 0 : H^0(Q) → H^1(X)` is bijective and `α 1` is not injective. -/
theorem main :
    ∀ (HX HN HQ : ℕ → Type)
      [∀ i, AddCommGroup (HX i)] [∀ i, AddCommGroup (HN i)] [∀ i, AddCommGroup (HQ i)]
      (α : ∀ i, HX i →+ HN i)
      (β : ∀ i, HN i →+ HQ i)
      (δ : ∀ i, HQ i →+ HX (i + 1)),
      (∀ i, (α i).range = (β i).ker) →
      (∀ i, (β i).range = (δ i).ker) →
      (∀ i, (δ i).range = (α (i + 1)).ker) →
      (∀ j, 1 ≤ j → Subsingleton (HQ j)) →
      (∀ i, 2 ≤ i → Function.Bijective (α i)) ∧
      (Function.Surjective (α 0) →
        Function.Injective (δ 0) ∧
        Function.Surjective (α 1) ∧
        (α 1).ker = (δ 0).range) ∧
      (Function.Surjective (α 0) →
        Subsingleton (HN 1) →
        Nontrivial (HQ 0) →
        Function.Bijective (δ 0) ∧ ¬ Function.Injective (α 1)) := by
  sorry

end OMA.S_mo_366586
