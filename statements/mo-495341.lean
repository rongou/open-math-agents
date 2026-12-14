import Mathlib.Algebra.Polynomial.Basic

/-!
# Failure of global sections equivalence for quasi-coherent sheaves on P^1_k

Source: https://mathoverflow.net/questions/495341
Credit: @yhay81

The question asks whether for a compact ringed space or scheme `X`, the
category of `O_X`-modules (or quasi-coherent sheaves `QCoh(X)`) is equivalent
to `Mod(Γ(O_X))` via the global sections functor `Γ`. As pointed out in the
comments (and acknowledged by the author), the projective line `P^1_k` is a
compact (proper) scheme over any field `k` for which `Γ(P^1_k, O) = k`, yet
the nonzero line bundle `O(-1)` has `Γ(P^1_k, O(-1)) = 0`, so the global
sections functor is not conservative (hence neither faithful nor an
equivalence).

Modeling the line bundle `O_{P^1_k}(d)` on the standard two-chart affine cover
`U_0 = Spec k[t]`, `U_∞ = Spec k[t⁻¹]` with transition `t^d`, a global section
is a pair `(p, q) : k[X] × k[X]` satisfying `t^d * p(t) = q(t⁻¹)` in
`k[t, t⁻¹]`, expressed coefficientwise as `GlobalSections k d`. If `Γ` were an
equivalence `QCoh(P^1_k) ≃ Mod(k)`, then every nonzero line bundle `O(d)`
would have nontrivial global sections. We state the existence of a field `k`
for which every `O_{P^1_k}(d)` has nontrivial global sections, and disprove it
(`OMA.disproof`) by showing `GlobalSections k (-1)` is trivial over every
field `k`.
-/

open Polynomial

namespace OMA.S_mo_495341

/-- Global sections of the line bundle `O_{P^1_k}(d)` on the two-chart affine
cover of `P^1_k`: pairs `(p, q) ∈ k[X] × k[X]` satisfying `t^d p(t) = q(t⁻¹)`
in `k[t, t⁻¹]`. -/
def GlobalSections (k : Type) [Field k] (d : ℤ) : Type :=
  {pq : Polynomial k × Polynomial k //
    ∀ n : ℤ,
      (if 0 ≤ n + d then pq.1.coeff (n + d).toNat else 0) =
      (if n ≤ 0 then pq.2.coeff (-n).toNat else 0)}

theorem main :
    ∃ (k : Type) (_ : Field k),
      ∀ d : ℤ, Nontrivial (GlobalSections k d) := by
  sorry

end OMA.S_mo_495341
