import OMAStatements.S_mo_271750
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Proof of symplectic orthogonal-complement involution on subspaces of ℂ⁴

We verify `sympJ.transpose = -sympJ`, `sympJ * sympJ = -1`, and the alternating and
nondegenerate properties of `sympForm` by direct coordinate computation on `Fin 4`.
For any subspace `V ≤ ℂ⁴`, the linear map `T : ℂ⁴ →ₗ[ℂ] Module.Dual ℂ V` induced by
`sympForm` has kernel `sympOrth V` and is surjective (every linear functional on `V`
extends to `ℂ⁴` and is represented by `(-sympJ).mulVec w`), so rank-nullity gives
`finrank V + finrank (sympOrth V) = 4`. Combined with `V ≤ sympOrth (sympOrth V)`, this
forces `sympOrth (sympOrth V) = V`. Finally, `span {e₀, e₁}` is checked directly to equal
its own orthogonal complement.
-/

namespace OMA.S_mo_271750_Proof

open OMA.S_mo_271750

private lemma sympJ_transpose : sympJ.transpose = -sympJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sympJ]

private lemma sympJ_mul_self : sympJ * sympJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sympJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private lemma sympForm_expand (u v : Fin 4 → ℂ) :
    sympForm u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
  simp [sympForm, dotProduct, Matrix.mulVec, Fin.sum_univ_four, sympJ]
  ring

private lemma sympForm_self (u : Fin 4 → ℂ) : sympForm u u = 0 := by
  rw [sympForm_expand]; ring

private lemma sympForm_skew (u v : Fin 4 → ℂ) : sympForm u v = -sympForm v u := by
  rw [sympForm_expand, sympForm_expand]; ring

private lemma sympForm_nondeg (u : Fin 4 → ℂ) (h : ∀ v : Fin 4 → ℂ, sympForm u v = 0) :
    u = 0 := by
  funext i
  fin_cases i
  · have h3 := h (Pi.single 3 1)
    rw [sympForm_expand] at h3
    simp [Pi.single_apply] at h3
    exact h3
  · have h2 := h (Pi.single 2 1)
    rw [sympForm_expand] at h2
    simp [Pi.single_apply] at h2
    exact h2
  · have h1 := h (Pi.single 1 1)
    rw [sympForm_expand] at h1
    simp [Pi.single_apply] at h1
    exact h1
  · have h0 := h (Pi.single 0 1)
    rw [sympForm_expand] at h0
    simp [Pi.single_apply] at h0
    exact h0

private noncomputable def orthMap (V : Submodule ℂ (Fin 4 → ℂ)) :
    (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ V where
  toFun v :=
    { toFun := fun u => sympForm u.1 v
      map_add' := fun u₁ u₂ => by
        simp only [Submodule.coe_add, sympForm, add_dotProduct]
      map_smul' := fun c u => by
        simp only [SetLike.val_smul, sympForm, smul_dotProduct, smul_eq_mul, RingHom.id_apply] }
  map_add' v₁ v₂ := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, sympForm,
      Matrix.mulVec_add, dotProduct_add]
  map_smul' c v := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, sympForm,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]

private lemma ker_orthMap (V : Submodule ℂ (Fin 4 → ℂ)) :
    LinearMap.ker (orthMap V) = sympOrth V := by
  ext v
  simp only [LinearMap.mem_ker, sympOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hv u hu
    have := LinearMap.congr_fun hv ⟨u, hu⟩
    exact this
  · intro hv
    ext ⟨u, hu⟩
    exact hv u hu

private lemma surjective_orthMap (V : Submodule ℂ (Fin 4 → ℂ)) :
    Function.Surjective (orthMap V) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := V) φ
  let w : Fin 4 → ℂ := fun i => ψ (Pi.single i 1)
  refine ⟨(-sympJ).mulVec w, ?_⟩
  ext ⟨u, hu⟩
  have hmul : sympJ.mulVec ((-sympJ).mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_neg, sympJ_mul_self, neg_neg, Matrix.one_mulVec]
  have hu_expand : u = ∑ i : Fin 4, u i • (Pi.single i (1 : ℂ) : Fin 4 → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change dotProduct u (sympJ.mulVec ((-sympJ).mulVec w)) = φ ⟨u, hu⟩
  rw [hmul, ← LinearMap.congr_fun hψ ⟨u, hu⟩]
  change dotProduct u w = ψ u
  conv_rhs => rw [hu_expand]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, w]

private lemma finrank_add_sympOrth (V : Submodule ℂ (Fin 4 → ℂ)) :
    Module.finrank ℂ V + Module.finrank ℂ (sympOrth V) = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (orthMap V)
  rw [LinearMap.range_eq_top.mpr (surjective_orthMap V), finrank_top,
    Subspace.dual_finrank_eq, ker_orthMap, Module.finrank_fin_fun] at hrn
  exact hrn

private lemma sympOrth_sympOrth (V : Submodule ℂ (Fin 4 → ℂ)) :
    sympOrth (sympOrth V) = V := by
  have hle : V ≤ sympOrth (sympOrth V) := by
    intro u hu v hv
    rw [sympForm_skew, hv u hu, neg_zero]
  have hdim1 := finrank_add_sympOrth V
  have hdim2 := finrank_add_sympOrth (sympOrth V)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma sympOrth_lagrangian :
    sympOrth (Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ))) =
      Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ)) := by
  set e0 : Fin 4 → ℂ := Pi.single 0 1
  set e1 : Fin 4 → ℂ := Pi.single 1 1
  ext v
  constructor
  · intro hv
    have h0 : sympForm e0 v = 0 := hv e0 (Submodule.subset_span (Set.mem_insert _ _))
    have h1 : sympForm e1 v = 0 := hv e1 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [sympForm_expand] at h0 h1
    simp [e0, e1, Pi.single_apply] at h0 h1
    have hv_eq : v = v 0 • e0 + v 1 • e1 := by
      funext i
      fin_cases i <;> simp [e0, e1, Pi.single_apply, h0, h1]
    rw [hv_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro hv u hu
    rw [Submodule.mem_span_pair] at hv hu
    obtain ⟨a, b, rfl⟩ := hv
    obtain ⟨c, d, rfl⟩ := hu
    rw [sympForm_expand]
    simp [e0, e1, Pi.single_apply]

end OMA.S_mo_271750_Proof

theorem OMA.solution : type_of% @OMA.S_mo_271750.main :=
  ⟨OMA.S_mo_271750_Proof.sympJ_transpose,
   OMA.S_mo_271750_Proof.sympJ_mul_self,
   OMA.S_mo_271750_Proof.sympForm_self,
   OMA.S_mo_271750_Proof.sympForm_nondeg,
   fun V => ⟨OMA.S_mo_271750_Proof.finrank_add_sympOrth V,
             OMA.S_mo_271750_Proof.sympOrth_sympOrth V⟩,
   OMA.S_mo_271750_Proof.sympOrth_lagrangian⟩
