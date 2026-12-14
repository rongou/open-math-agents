import Mathlib

/-!
# Fundamental group of the complement homogeneous variety in $\mathbb{C}P^{n-1}$

Source: https://mathoverflow.net/questions/199606 (question by userX10, 2015; no answers at the time of
formalization).

The source question, verbatim: "Let $f,g:\mathbb{C}^n\to \mathbb{C}$ are two irreducible homogeneous
polynomials. If there is a homeomorphism $h:\mathbb{C}^n\to \mathbb{C}^n$ such that $h(X)=Y$ and
$h(0)=0$, where $X=f^{-1}(0)$ and $Y=g^{-1}(0)$, then is true that $\pi_1(\mathbb{C}P^{n-1}\setminus X^*)$
is isomorphic the $\pi_1(\mathbb{C}P^{n-1}\setminus Y^*)$? (here $\pi_1$ denotes the first fundamental
group and $A^*$ is the image of $A$ by canonical projection $p:\mathbb{C}^n\setminus\{0\}\to
\mathbb{C}P^{n-1}$)."

What is stated. `main` is the yes/no question in its natural universal reading: for every `n`, and
every pair of irreducible homogeneous polynomials `f, g` in `n` complex variables, if some
homeomorphism `h` of `ℂ^n` fixes `0` and maps the zero set `X = f⁻¹(0)` onto `Y = g⁻¹(0)`, then the
fundamental groups of the complements `ℂP^{n-1} \ X*` and `ℂP^{n-1} \ Y*` are isomorphic. The
conclusion `∃ x y, Nonempty (π₁ at x ≃* π₁ at y)` says "π₁ is isomorphic" with base points left
open. The two complements are path connected (complements of proper hypersurfaces in an irreducible
projective space are connected manifolds), so this is the same as asking for isomorphism at any
chosen base points. The body of `main` is `sorry`; this file only fixes the statement.

Conventions.
- `ℂ^n` is `Fin n → ℂ` with its product topology (the usual topology).
- A polynomial function `f : ℂ^n → ℂ` is `MvPolynomial.eval`, and `f⁻¹(0)` is `zeroSet f`.
- "Irreducible" is Mathlib's `Irreducible` in the monoid `MvPolynomial (Fin n) ℂ`. "Homogeneous"
  is Mathlib's `IsHomogeneous` for some degree `d`, which is allowed to depend on `f`.
- `ℂP^{n-1}` is Mathlib's `Projectivization ℂ (Fin n → ℂ)`. Mathlib does not yet put a topology on
  it, so `projTopology` supplies the quotient topology from `ℂ^n \ {0}`, which is the usual one.
- `A*` is `projImage A`, the image of `A \ {0}` under `p : ℂ^n \ {0} → ℂP^{n-1}`. Here `A` is a cone,
  and `0` is in `zeroSet f` for every homogeneous `f` of positive degree, so `A \ {0}` is exactly the
  set the source projects.
- `π₁(U, x)` is Mathlib's `FundamentalGroup U x`, the group of loops at `x` up to homotopy, for `U`
  the subspace `(projImage X)ᶜ` of `ℂP^{n-1}`.
-/

namespace OMA.S_mo_199606

open MvPolynomial

/-- The projective space `ℂP^{n-1} = ℙ ℂ (ℂ^n)` carries the quotient topology from `ℂ^n \ {0}`,
through the quotient map `Projectivization.mk`. -/
instance projTopology (n : ℕ) : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ (Fin n → ℂ))))

/-- The zero set `f⁻¹(0) ⊆ ℂ^n` of a polynomial function `f : ℂ^n → ℂ`. -/
def zeroSet {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  {x | MvPolynomial.eval x f = 0}

/-- `A*`: the image of `A \ {0}` under the canonical projection `p : ℂ^n \ {0} → ℂP^{n-1}`. -/
def projImage {n : ℕ} (A : Set (Fin n → ℂ)) : Set (Projectivization ℂ (Fin n → ℂ)) :=
  {P | ∃ v ∈ A, ∃ hv : v ≠ 0, P = Projectivization.mk ℂ v hv}

/-- The homogeneous variety problem, universal form: for all `n`, irreducible homogeneous `f`, `g`
in `n` variables, and a homeomorphism `h` of `ℂ^n` with `h(0) = 0` and `h(f⁻¹(0)) = g⁻¹(0)`, the
fundamental groups of `ℂP^{n-1} \ X*` and `ℂP^{n-1} \ Y*` are isomorphic (for some base points). -/
theorem main : ∀ (n : ℕ) (f g : MvPolynomial (Fin n) ℂ),
    Irreducible f → Irreducible g →
    (∃ d, f.IsHomogeneous d) → (∃ d, g.IsHomogeneous d) →
    (∃ h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ), h '' zeroSet f = zeroSet g ∧ h 0 = 0) →
    ∃ (x : ↥(projImage (zeroSet f))ᶜ) (y : ↥(projImage (zeroSet g))ᶜ),
      Nonempty (FundamentalGroup ↥(projImage (zeroSet f))ᶜ x ≃*
        FundamentalGroup ↥(projImage (zeroSet g))ᶜ y) := by
  sorry

end OMA.S_mo_199606
