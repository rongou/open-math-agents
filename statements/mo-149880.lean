import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! # Upper bound on the rank of cycles modulo numerical equivalence by Betti numbers
Source: https://mathoverflow.net/questions/149880

The question asks whether the Picard number `ρ(X)` is bounded above by the
second Betti number `b₂(X)` in positive characteristic. As noted in the
comments, this holds for cycles of any codimension `p` in any characteristic:
numerical equivalence is coarser than homological equivalence (`ker c ≤ K_num`),
so the group of cycles modulo numerical equivalence `Z / K_num` is a quotient of
`Z / ker c`, whose rationalization `(Z / ker c) ⊗_ℤ ℚ` injects into the
cohomology group `V` (modeled as a finite-dimensional `ℚ`-vector space, or
analogously over `ℚ_ℓ` via the `ℚ_ℓ`-linearized cycle class map).

We formalize the exact algebraic theorem: for any abelian group `Z` (cycles),
finite-dimensional `ℚ`-vector space `V` (cohomology), additive cycle class map
`c : Z →+ V`, and subgroup `K_num : AddSubgroup Z` containing `c.ker`,
(1) the induced `ℚ`-linear map `ℚ ⊗_ℤ (Z ⧸ c.ker) →ₗ[ℚ] V` is injective;
(2) `Module.Finite ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num))`;
(3) `Module.finrank ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) ≤ Module.finrank ℚ V`.

Credit: @yhay81
-/

namespace OMA.S_mo_149880

open TensorProduct

theorem main :
    ∀ (Z V : Type) [AddCommGroup Z] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
      (c : Z →+ V) (K_num : AddSubgroup Z),
      c.ker ≤ K_num →
      Module.Finite ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) ∧
      Module.finrank ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) ≤ Module.finrank ℚ V := by
  sorry

end OMA.S_mo_149880
