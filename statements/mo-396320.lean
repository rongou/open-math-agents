import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cyclic multiplicative group of a finite field and count of n-th roots of unity

Source: https://mathoverflow.net/questions/396320 (question body).

In setting up diagonal automorphisms of `D_n(q)`, the question uses the fact that for a finite
field `F`, the multiplicative group `Fˣ` is cyclic. We formalize this fact together with the
consequence that for every `n : ℕ`, the number of `n`-th roots of unity in `Fˣ` equals
`Nat.gcd n (Fintype.card F - 1)`.

Conventions: `F` is a finite field (`[Field F] [Fintype F]`), its multiplicative group is `Fˣ`,
cyclicity is `IsCyclic Fˣ`, and the count of `n`-th roots of unity is `Nat.card {x : Fˣ // x ^ n = 1}`.

Credit: @yhay81

Not stated here: root lattice homomorphisms `ℤΦ → Fˣ`, diagonal automorphisms of `D_n(q)`,
and the inertia subgroup question for irreducible characters.
-/

namespace OMA.S_mo_396320

theorem main :
    ∀ (F : Type) [Field F] [Fintype F],
      IsCyclic Fˣ ∧
      ∀ n : ℕ, Nat.card {x : Fˣ // x ^ n = 1} = Nat.gcd n (Fintype.card F - 1) := by
  sorry

end OMA.S_mo_396320
