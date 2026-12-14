import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_272931

/--
MO 272931 asks whether, for a fixed `h`-dimensional subspace `Γ ⊆ V`, the rank `k - h`
quotient bundle `E` over `X = {H ∈ Gr(k, V) | Γ ⊆ H}` with fiber `H / Γ` extends to a
vector bundle `F` on all of `Gr(k, V)`.

As shown in the top-voted answer for `h = k - 1`, the determinant line bundle `det(H)` on
`Gr(k, V)` restricts to `E` on `X`: fixing a basis `b : Fin h → Γ` of `Γ` trivializes
`det(Γ)`, and contracting an alternating `k`-form `ω ∈ det(H)* = AlternatingMap K H K (Fin (h + 1))`
with `(b 0, ..., b (h - 1))` yields a canonical `K`-linear isomorphism
`AlternatingMap K H K (Fin (h + 1)) ≃ₗ[K] ((H ⧸ Γ) →ₗ[K] K)` (dual to `det(H) ≃ₗ[K] H ⧸ Γ`)
depending only on the fixed basis `b` of `Γ`.

Credit: @yhay81
-/
theorem main :
    ∀ (K H : Type) [Field K] [AddCommGroup H] [Module K H] [Module.Finite K H]
      (h : ℕ) (_hdim : Module.finrank K H = h + 1)
      (Γ : Submodule K H) (b : Module.Basis (Fin h) K Γ),
      ∃ e : AlternatingMap K H K (Fin (h + 1)) ≃ₗ[K] ((H ⧸ Γ) →ₗ[K] K),
        ∀ (ω : AlternatingMap K H K (Fin (h + 1))) (w : H),
          e ω (Submodule.Quotient.mk w) = ω (Fin.snoc (fun i : Fin h => (b i : H)) w) := by
  sorry

end OMA.S_mo_272931
