import OMAStatements.S_mo_194041
import Mathlib

open OMA.S_mo_194041

theorem OMA.solution : type_of% @OMA.S_mo_194041.main := by
  let δ : RatXY := algebraMap PolyXY RatXY (MvPolynomial.X 0 - MvPolynomial.X 1)
  have hδ : δ ≠ 0 := fun h => by
    have h0 := IsFractionRing.injective PolyXY RatXY (h.trans (map_zero _).symm)
    exact (by decide : (0 : Fin 2) ≠ 1) (MvPolynomial.X_injective (sub_eq_zero.mp h0))
  have hsδ : swapXY δ = -δ := by
    simp [swapXY, δ, MvPolynomial.renameEquiv, MvPolynomial.rename_X, neg_sub]
  have hinv (z : RatXY) : swapXY (swapXY z) = z := by
    have h : swapXY.symm = swapXY := by simp [swapXY, MvPolynomial.renameEquiv_symm]
    exact h ▸ swapXY.symm_apply_apply z
  let P : Submodule ℚ RatXY := (swapXY.toLinearMap - LinearMap.id).ker
  have memP {z : RatXY} : z ∈ P ↔ swapXY z = z := by simp [P, sub_eq_zero]
  have hmem (z : RatXY) (s : ℚ) :
      ((z + swapXY z) + s * (z - swapXY z) / δ) / 4 ∈ P := memP.mpr <| by
    simp [map_div₀, map_ofNat, map_ratCast, hinv, hsδ]
    field_simp [hδ]; ring
  let e : (P × P) ≃ₗ[ℚ] RatXY :=
    { toFun := fun w => (w.1 : RatXY) * (1 + δ) + (w.2 : RatXY) * (1 - δ)
      invFun := fun z => (⟨_, hmem z 1⟩, ⟨_, hmem z (-1)⟩)
      map_add' := fun p q => by change ((p.1 : RatXY) + q.1) * _ + ((p.2 : RatXY) + q.2) * _ = _; ring
      map_smul' := fun c w => by
        change (c • (w.1 : RatXY)) * _ + (c • (w.2 : RatXY)) * _ = c • _
        simp only [Algebra.smul_def]; ring
      left_inv := fun ⟨p, q⟩ => Prod.ext
        (Subtype.ext <| by
          dsimp only
          simp [hsδ, memP.mp p.2, memP.mp q.2]
          field_simp [hδ]; ring)
        (Subtype.ext <| by
          dsimp only
          simp [Rat.cast_neg, hsδ, memP.mp p.2, memP.mp q.2]
          field_simp [hδ]; ring)
      right_inv := fun z => by
        dsimp only
        simp only [Rat.cast_neg, Rat.cast_one]
        field_simp [hδ]; ring }
  let b := Module.Basis.ofVectorSpace ℚ P
  refine ⟨_, (b.prod b).map e, Equiv.sumComm _ _, fun i => ?_⟩
  rcases i with i | i <;>
    simp [e, Module.Basis.prod_apply, hsδ, memP.mp (b i).2, sub_eq_add_neg]
