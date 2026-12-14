import Mathlib

/-!
# Products of spaces containing no copies of $\ell_2(\Gamma)$

Source: https://mathoverflow.net/questions/163210 (posed by M. González; not answered there at the
time of formalization).

The source question, verbatim: "Given an infinite set $\Gamma$, I would like to know if the class of
Banach spaces containing no copies of $\ell_2(\Gamma)$ is stable under finite products. When
$\Gamma$ is countable the answer is positive. ..."

What is stated. The main theorem says: for every infinite index set `Γ`, every finite family
`(X i)_{i ∈ ι}` (with `ι` a finite type) of Banach spaces, each of which contains no copy of
`ℓ₂(Γ)`, has a product `∏ i, X i` that contains no copy of `ℓ₂(Γ)`. This is the stability of the
class under finite products, for arbitrary (possibly uncountable) infinite `Γ`. The countable case
is mentioned in the source as known and is a special case of the statement, not a hypothesis.

Conventions and interpretation choices.
* "Banach space" is read literally: a complete normed space over the scalar field `𝕜`, with `𝕜`
  either `ℝ` or `ℂ`. The source does not fix the field, so the statement is made for every
  `𝕜 : Type` with `[RCLike 𝕜]`, which covers both fields at once.
* "`Z` contains a copy of `W`" means that some isomorphic embedding of `W` into `Z` exists, i.e. a
  bounded linear map `T : W → Z` that is bounded below, `c ‖w‖ ≤ ‖T w‖` for some `c > 0`. Such a
  `T` is injective and has closed range, so its image is a closed subspace isomorphic to `W`. This is
  the usual meaning of "copy" (isomorphic copy, not necessarily isometric).
* `ℓ₂(Γ)` over `𝕜` is Mathlib's `lp (fun _ : Γ => 𝕜) 2`, the space of square-summable families
  indexed by `Γ`, with its standard Banach space structure.
* The product `∏ i, X i` of a finite family is Mathlib's function-space product `(i : ι) → X i`,
  which carries the sup norm; it is a Banach space, and containing a copy is invariant under
  equivalent norms, so the choice of product norm does not matter. Finite products include the
  empty product; the statement is about all finite index types, as the source asks for finite
  products in general.
* No natural-number subtraction, division or junk values occur in the statement.
-/

namespace OMA.S_mo_163210

/-- `Z` contains a copy of `W` over `𝕜`: there is a bounded linear map `T : W → Z` and a constant
`c > 0` with `c ‖w‖ ≤ ‖T w‖` for all `w`, i.e. `T` is an isomorphic embedding of `W` onto a closed
subspace of `Z`. -/
def ContainsCopy (𝕜 : Type) [RCLike 𝕜] (W Z : Type) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] : Prop :=
  ∃ T : W →L[𝕜] Z, ∃ c : ℝ, 0 < c ∧ ∀ w : W, c * ‖w‖ ≤ ‖T w‖

/-- For every scalar field `𝕜 ∈ {ℝ, ℂ}` (as `RCLike 𝕜`), every infinite index set `Γ`, and every
finite family `(X i)_{i ∈ ι}` of Banach spaces over `𝕜` none of which contains a copy of
`ℓ₂(Γ)`, the product `∏ i, X i` contains no copy of `ℓ₂(Γ)`. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ] (ι : Type) [Fintype ι]
      (X : ι → Type) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
      [∀ i, CompleteSpace (X i)],
      (∀ i, ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) (X i)) →
        ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) ((i : ι) → X i) := by
  sorry

end OMA.S_mo_163210
