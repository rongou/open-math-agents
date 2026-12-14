import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.ZMod.Defs

/-!
# Swap-action decomposition of V ⊗_{𝔽₂} V into trivial and free ℤ/2-submodules

Source: https://mathoverflow.net/questions/407995 (comments on the question).

In explaining the `ℤ/2`-module structure of `H*(X², 𝔽₂) ≅ H*(X, 𝔽₂) ⊗_{𝔽₂} H*(X, 𝔽₂)` under
the factor-swap involution `τ(x ⊗ y) = y ⊗ x`, the comments note that for a basis `{a_i}` of
`V = H*(X, 𝔽₂)`, `V ⊗_{𝔽₂} V` decomposes as `T ⊕ F`, where `T` is spanned by `{a_i ⊗ a_i}`
(with trivial `ℤ/2`-action) and `F` is spanned by `{a_i ⊗ a_j | i ≠ j}` (a free `𝔽₂[ℤ/2]`-module
whose `ℤ/2`-invariant subspace `H⁰(ℤ/2, F)` is spanned by `{a_i ⊗ a_j + a_j ⊗ a_i | i < j}`).

This formalization states this decomposition for any `ZMod 2`-vector space `V` with a linearly
ordered basis `b : Module.Basis ι (ZMod 2) V`:
1. `IsCompl (diagSubmodule b) (offDiagSubmodule b)` (direct-sum decomposition `T ⊕ F`),
2. `∀ x ∈ diagSubmodule b, TensorProduct.comm (ZMod 2) V V x = x` (trivial swap action on `T`),
3. `{x : V ⊗[ZMod 2] V | x ∈ offDiagSubmodule b ∧ TensorProduct.comm (ZMod 2) V V x = x}`
   equals `(symOffDiagSubmodule b : Set _)`, the span of `{b i ⊗ₜ b j + b j ⊗ₜ b i | i < j}`.

Credit: @yhay81

Not stated here: the main question computing the full mod 2 cohomology ring `H*(BG, ℤ₂)` and
Steenrod algebra module structure for `G = ℤ₂ ⋉ B²ℤ²`.
-/

namespace OMA.S_mo_407995

open scoped TensorProduct

/-- The diagonal submodule `T = span {b i ⊗ₜ b i}` of `V ⊗[ZMod 2] V`. -/
def diagSubmodule {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) : Submodule (ZMod 2) (V ⊗[ZMod 2] V) :=
  Submodule.span (ZMod 2) (Set.range fun i : ι => b i ⊗ₜ[ZMod 2] b i)

/-- The off-diagonal submodule `F = span {b i ⊗ₜ b j | i ≠ j}` of `V ⊗[ZMod 2] V`. -/
def offDiagSubmodule {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) : Submodule (ZMod 2) (V ⊗[ZMod 2] V) :=
  Submodule.span (ZMod 2) {x | ∃ i j : ι, i ≠ j ∧ x = b i ⊗ₜ[ZMod 2] b j}

/-- The symmetric off-diagonal submodule `span {b i ⊗ₜ b j + b j ⊗ₜ b i | i < j}` of
`V ⊗[ZMod 2] V`. -/
def symOffDiagSubmodule {ι V : Type} [LinearOrder ι] [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) : Submodule (ZMod 2) (V ⊗[ZMod 2] V) :=
  Submodule.span (ZMod 2)
    {x | ∃ i j : ι, i < j ∧ x = b i ⊗ₜ[ZMod 2] b j + b j ⊗ₜ[ZMod 2] b i}

/-- For any `ZMod 2`-vector space `V` with a linearly ordered basis `b`, `V ⊗[ZMod 2] V` splits
as `T ⊕ F`, the swap involution `TensorProduct.comm` acts trivially on `T`, and its fixed points
in `F` are precisely `span {b i ⊗ₜ b j + b j ⊗ₜ b i | i < j}`. -/
theorem main :
    ∀ {ι V : Type} [LinearOrder ι] [AddCommGroup V] [Module (ZMod 2) V]
      (b : Module.Basis ι (ZMod 2) V),
      IsCompl (diagSubmodule b) (offDiagSubmodule b) ∧
      (∀ x ∈ diagSubmodule b, TensorProduct.comm (ZMod 2) V V x = x) ∧
      ({x : V ⊗[ZMod 2] V |
        x ∈ offDiagSubmodule b ∧ TensorProduct.comm (ZMod 2) V V x = x} =
        (symOffDiagSubmodule b : Set (V ⊗[ZMod 2] V))) := by
  sorry

end OMA.S_mo_407995
