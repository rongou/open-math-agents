import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Integral Schur-Weyl duality

Source: https://mathoverflow.net/questions/487375 (question body: the diagonal action of `GL(V)`
on `V^{⊗ r}` commutes with the place-permutation action of the symmetric group `S_r`).
Credit: @yhay81

For any commutative ring `K`, `K`-module `V`, and `r : ℕ`, we model `V^{⊗ r}` as
`PiTensorProduct K (fun _ : Fin r => V)`. The diagonal action of `g : V ≃ₗ[K] V` is given by
`PiTensorProduct.map (fun _ : Fin r => g.toLinearMap)`, and the place-permutation action of
`σ : Equiv.Perm (Fin r)` is given by `PiTensorProduct.reindex K (fun _ : Fin r => V) σ`. We state
that these two actions commute on every element `x : PiTensorProduct K (fun _ : Fin r => V)`.

Not stated here: Doty's double centralizer theorem in positive characteristic or the equivalence
between Weyl filtrations and cell filtrations of `K[S_r]`-modules.
-/

namespace OMA.S_mo_487375

theorem main :
    ∀ (K V : Type) [CommRing K] [AddCommGroup V] [Module K V] (r : ℕ)
      (g : V ≃ₗ[K] V) (σ : Equiv.Perm (Fin r))
      (x : PiTensorProduct K (fun _ : Fin r => V)),
      PiTensorProduct.map (fun _ : Fin r => g.toLinearMap)
        (PiTensorProduct.reindex K (fun _ : Fin r => V) σ x) =
      PiTensorProduct.reindex K (fun _ : Fin r => V) σ
        (PiTensorProduct.map (fun _ : Fin r => g.toLinearMap) x) := by
  sorry

end OMA.S_mo_487375
