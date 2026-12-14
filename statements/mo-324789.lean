import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Canonical isomorphism `V* ⊗ V ≃ End(V)` and `V^{⊗2} ⊗ (V*)^{⊗2} ≃ End(End(V))`

Source: https://mathoverflow.net/questions/324789 (question body).
In discussing Spin Shimura varieties, the question uses the identification
`V^{⊗2} ⊗ (V^∨)^{⊗2} = End(End(V))` for a finite-dimensional vector space `V`. We formalize
for any field `k` and finite-dimensional `k`-vector space `V` (`[Module.Finite k V]`):
(1) there is a `k`-linear equivalence `e : (Module.Dual k V ⊗[k] V) ≃ₗ[k] Module.End k V`
sending `φ ⊗ₜ[k] v` to the rank-one endomorphism `w ↦ φ w • v`;
(2) `Nonempty (((V ⊗[k] V) ⊗[k] (Module.Dual k V ⊗[k] Module.Dual k V)) ≃ₗ[k] Module.End k (Module.End k V))`.
Credit: @yhay81

Not stated here: the open question on Kuga-Satake / Madapusi Pera tensors and integral
canonical models of Spin Shimura varieties.
-/

namespace OMA.S_mo_324789

open scoped TensorProduct

theorem main :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V],
      (∃ e : (Module.Dual k V ⊗[k] V) ≃ₗ[k] Module.End k V,
        ∀ (φ : Module.Dual k V) (v w : V), e (φ ⊗ₜ[k] v) w = φ w • v) ∧
      Nonempty (((V ⊗[k] V) ⊗[k] (Module.Dual k V ⊗[k] Module.Dual k V)) ≃ₗ[k]
        Module.End k (Module.End k V)) := by
  sorry

end OMA.S_mo_324789
