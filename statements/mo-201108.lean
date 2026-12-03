import Mathlib

/-!
# Holomorphic curves invariant by lattices

Source: https://mathoverflow.net/questions/201108 (asked by user42721, 2015-03-26)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, verbatim:

> Suppose I have an entire function $f : \mathbb{C} \longrightarrow \mathbb{C}^n$ for $n \geq 1$.
> Let $C$ be the curve $f(\mathbb{C})$ in $\mathbb{C}^n$.
> Let $\Lambda$ be a lattice in $\mathbb{C}^n$ (free $\mathbb{Z}$-submodule of rank $2n$) and assume
> that $\mathbb{C}^n/\Lambda$ is algebraic - it is an abelian variety.
> Suppose that $C$ is stable by $\Lambda$ i.e. $C + \lambda = C$ for all $\lambda$ in $\Lambda$.
> What conditions that imposes on $f$? I think it should impose that $f$ is a linear function but
> I have no proof.

`main` states the asker's guess ("`f` is a linear function"), for every `n ≥ 1`, exactly as asked.

How every notion is read:
* `ℂⁿ` is `Fin n → ℂ`; "entire" is `Differentiable ℂ f` (holomorphic on all of `ℂ`).
* "lattice in `ℂⁿ`, free `ℤ`-submodule of rank `2n`" is read in the standard sense (a full-rank
  discrete subgroup, so that `ℂⁿ/Λ` is a complex torus): `Λ` is the `ℤ`-span of `2n` vectors
  `v : Fin (2 * n) → ℂⁿ` that are linearly independent over `ℝ` (hence an `ℝ`-basis of `ℂⁿ`).
* "`ℂⁿ/Λ` is an abelian variety" is read through the Riemann conditions (Lefschetz / Appell–Humbert:
  a complex torus is projective algebraic iff it carries a positive line bundle): there is a
  positive-definite Hermitian form `H(z, w) = zᴴ M w` on `ℂⁿ` (`M.PosDef`) whose imaginary part
  takes integer values on `Λ × Λ`.
* "`C + λ = C` for all `λ ∈ Λ`" is `(· + λ) '' Set.range f = Set.range f` for all `λ ∈ Λ`.
* "`f` is a linear function" is read in the weakest (most generous) sense, `f` affine:
  `f z = z • a + b` for some `a b : ℂⁿ` (every `ℂ`-linear map `ℂ → ℂⁿ` has this form with `b = 0`).
  So a refutation of `main` also refutes the stricter reading "`f` is `ℂ`-linear".

Note (MathOverflow comments): for `n = 1` the hypothesis only says that `f` is surjective, so every
nonconstant polynomial satisfies it; and for `n > 1` no affine `f` can satisfy it at all.
-/

namespace OMA.S_mo_201108

-- `Matrix.PosDef` over `ℂ` uses the (scoped) partial order of `ℂ`.
open scoped ComplexOrder

/-- The asker's guess: an entire curve in `ℂⁿ` that is stable under a lattice `Λ` with `ℂⁿ/Λ`
an abelian variety is (affine) linear. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
    ∀ f : ℂ → (Fin n → ℂ), Differentiable ℂ f →
    ∀ v : Fin (2 * n) → (Fin n → ℂ), LinearIndependent ℝ v →
    (∃ M : Matrix (Fin n) (Fin n) ℂ, M.PosDef ∧
      ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∀ ℓ' ∈ Submodule.span ℤ (Set.range v),
        ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m) →
    (∀ ℓ ∈ Submodule.span ℤ (Set.range v),
      (fun x => x + ℓ) '' Set.range f = Set.range f) →
    ∃ a b : Fin n → ℂ, ∀ z : ℂ, f z = z • a + b := by
  sorry

end OMA.S_mo_201108
