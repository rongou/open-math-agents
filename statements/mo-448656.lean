import Mathlib
/-! # Subcoalgebras of symmetric algebra
https://mathoverflow.net/questions/448656

Use arbitrary polynomial seeds. Each seed supplies a block spanned by its descendants:
repeatedly take coefficients in the Taylor expansion in fresh variables. The sums of
these blocks, with no conditions on the seeds, are exactly the subcoalgebras.
-/
namespace OMA.S_mo_448656
open MvPolynomial TensorProduct
universe u
abbrev P (ι K : Type u) [Field K] := MvPolynomial ι K
noncomputable def delta {ι K : Type u} [Field K] : P ι K →ₐ[K] (P ι K ⊗[K] P ι K) :=
  aeval (fun i => (X i : P ι K) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (X i : P ι K))
noncomputable def slice {ι K : Type u} [Field K] (a : ι →₀ ℕ) : (P ι K ⊗[K] P ι K) →ₗ[K] P ι K :=
  (TensorProduct.lid K (P ι K)).toLinearMap.comp (TensorProduct.map (MvPolynomial.lcoeff K a) LinearMap.id)
noncomputable def descend {ι K : Type u} [Field K] (f : P ι K) : List (ι →₀ ℕ) → P ι K
  | [] => f
  | a :: l => slice (K := K) a ((delta (K := K) (ι := ι)) (descend f l))
noncomputable def block {ι K : Type u} [Field K] (f : P ι K) : Submodule K (P ι K) :=
  Submodule.span K (Set.range (descend f))
theorem main : ∀ (K ι : Type u) [Field K] (S : Submodule K (P ι K)),
    (∀ f ∈ S, (delta (K := K) (ι := ι)) f ∈ LinearMap.range (TensorProduct.map S.subtype S.subtype)) ↔
    ∃ F : Set (P ι K), S = ⨆ f ∈ F, block f := by sorry
end OMA.S_mo_448656
