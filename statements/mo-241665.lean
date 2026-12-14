import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finitely generated torsion-free abelian groups are free of finite rank

Source: https://mathoverflow.net/questions/241665 (comment on the unanswered question).
Credit: @yhay81

In the first comment on the question, the commenter notes that if $H_3(X, \mathbb{Z})$ is
torsion-free, then (as a finitely generated torsion-free abelian group) it is isomorphic to
$\mathbb{Z}^n$ for some finite rank $n$. This algebraic fact is stated here: every finitely
generated torsion-free $\mathbb{Z}$-module `M` is isomorphic as an additive abelian group to
`Fin d → ℤ` for some `d : ℕ`.

Not stated here: the question's main query about compact complex 3-folds with
$b^1 = b^2 = h^{1,2} = 0$, the evenness of the rank of $H_3$ on a compact 6-manifold, or the
surgery-theoretic diffeomorphism to a connected sum of copies of $S^3 \times S^3$.
-/

namespace OMA.S_mo_241665

/-- Every finitely generated torsion-free abelian group is isomorphic to `Fin d → ℤ` for some
`d : ℕ`. -/
theorem main :
    ∀ (M : Type) [AddCommGroup M] [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M],
      ∃ d : ℕ, Nonempty (M ≃+ (Fin d → ℤ)) := by
  sorry

end OMA.S_mo_241665
