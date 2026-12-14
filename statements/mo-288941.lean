import Mathlib

/-!
# The adjoint of the shift on a tree with two parents per vertex is √2 times a proper isometry

Source: https://mathoverflow.net/questions/288941 ("Shift on trivalent directed tree, operator
and von Neumann algebra"). Every vertex `v` of the tree has one child `c v` and two parents.
On `H = ℓ²(V)` the shift `S` sends the basis vector `e_v` to `e_{c v}`; its adjoint `S*` sums
over the two parents. The first comment says that `S` is, up to a scalar, a coisometry; the
asker replies that `(√2/2) S*` is a proper isometry (and then applies Coburn's theorem).

Conventions: the tree is any type `V` (nonempty) with a child map `c : V → V` whose fibres
`{v | c v = w}` all have exactly two elements; vectors of `H` are functions `f : V → ℂ` with
`Memℓp f 2`. On functions, the adjoint is `(S* f)(v) = f (c v)` (since `S e_v = e_{c v}`).
The statement says:

* `S*` maps `ℓ²(V)` to itself with `‖S* f‖² = 2 ‖f‖²`, i.e. `(√2/2) S*` is an isometry
  (the norms written as `∑' v, ‖·‖ ^ 2`);
* the isometry is proper (not unitary): some nonzero `g ∈ ℓ²(V)` is orthogonal to the whole
  range of `S*`, i.e. `∑' v, conj (g v) * f (c v) = 0` for every `f ∈ ℓ²(V)`.

Credit: @yhay81

Not covered: the question's main asks about the von Neumann algebra `W*(S)` (hyperfinite,
factor, type), Coburn's theorem and the Toeplitz algebra, and the type `I_∞` claim of the
second comment.
-/

namespace OMA.S_mo_288941

theorem main : ∀ (V : Type) [Nonempty V] (c : V → V),
    (∀ w : V, Nat.card {v : V // c v = w} = 2) →
      (∀ f : V → ℂ, Memℓp f 2 →
        Memℓp (fun v => f (c v)) 2 ∧ ∑' v, ‖f (c v)‖ ^ 2 = 2 * ∑' w, ‖f w‖ ^ 2) ∧
      (∃ g : V → ℂ, Memℓp g 2 ∧ g ≠ 0 ∧
        ∀ f : V → ℂ, Memℓp f 2 → ∑' v, star (g v) * f (c v) = 0) := by
  sorry

end OMA.S_mo_288941
