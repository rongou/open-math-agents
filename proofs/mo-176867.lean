import OMAStatements.S_mo_176867

open OMA.S_mo_176867

namespace OMA.P_mo_176867

open TensorProduct

abbrev E := Module.End (ZMod 4) (Fin 2 → ZMod 4)

abbrev C := Subalgebra.centralizer (ZMod 4) ({x₀} : Set E)

def β (M : E) : ZMod 4 := M (Pi.single 1 1) 0

def h (b : ZMod 4) : ZMod 4 := ((b.val / 2 : ℕ) : ZMod 4)

lemma k1 : ∀ a b c : ZMod 4, 2 * a = 0 → 2 * b = 0 → 2 * c = 0 →
    a * h (b + c) = a * h b + a * h c := by
  unfold h; decide

lemma k2 : ∀ r a b : ZMod 4, 2 * a = 0 → 2 * b = 0 →
    a * h (r * b) = r * (a * h b) := by
  unfold h; decide

lemma x0_single : x₀ (Pi.single 1 1) = (2 : ZMod 4) • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [x₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma x0_zero (v : Fin 2 → ZMod 4) : x₀ v 0 = 0 := by
  simp [x₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma two_beta (M : E) (hM : M ∈ C) : 2 * β M = 0 := by
  rw [Subalgebra.mem_centralizer_iff] at hM
  have h1 := hM x₀ (Set.mem_singleton _)
  have h2 := congrArg (fun F : E => F (Pi.single 1 1) 0) h1
  simp only [Module.End.mul_apply, x0_zero, x0_single, map_smul, Pi.smul_apply, smul_eq_mul] at h2
  exact h2.symm

lemma beta_add (M N : E) : β (M + N) = β M + β N := by simp [β]

lemma beta_smul (r : ZMod 4) (M : E) : β (r • M) = r * β M := by simp [β]

noncomputable def φ : C →ₗ[ZMod 4] C →ₗ[ZMod 4] ZMod 4 :=
  LinearMap.mk₂ (ZMod 4) (fun M N => β M.1 * h (β N.1))
    (fun M M' N => by simp only [Subalgebra.coe_add, beta_add, add_mul])
    (fun r M N => by simp only [Subalgebra.coe_smul, beta_smul, smul_eq_mul, mul_assoc])
    (fun M N N' => by
      simp only [Subalgebra.coe_add, beta_add]
      exact k1 _ _ _ (two_beta _ M.2) (two_beta _ N.2) (two_beta _ N'.2))
    (fun r M N => by
      simp only [Subalgebra.coe_smul, beta_smul, smul_eq_mul]
      exact k2 _ _ _ (two_beta _ M.2) (two_beta _ N.2))

noncomputable def e12 : E := Matrix.toLin' !![0, 1; 0, 0]

noncomputable def f : E := (2 : ZMod 4) • e12

lemma f_mem : f ∈ C := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [f, e12, x₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> decide

lemma beta_f : β f = 2 := by
  simp [β, f, e12, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma map_f : TensorProduct.map f f = 0 := by
  rw [f, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]
  have : (2 : ZMod 4) * 2 = 0 := by decide
  rw [this, zero_smul]

end OMA.P_mo_176867

open OMA.P_mo_176867 in
theorem OMA.solution : type_of% @OMA.S_mo_176867.main := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | tmul F G =>
      rw [Subalgebra.mem_centralizer_iff]
      have hF := Subalgebra.mem_centralizer_iff (ZMod 4) |>.mp F.2 x₀ (Set.mem_singleton _)
      have hG := Subalgebra.mem_centralizer_iff (ZMod 4) |>.mp G.2 x₀ (Set.mem_singleton _)
      simp only [canon, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Subalgebra.coe_val, TensorProduct.homTensorHomMap_apply]
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        beta_reduce
        rw [show LinearMap.rTensor (Fin 2 → ZMod 4) x₀ = TensorProduct.map x₀ LinearMap.id from rfl,
          ← TensorProduct.map_mul, ← TensorProduct.map_mul, hF]
        rfl
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        beta_reduce
        rw [show LinearMap.lTensor (Fin 2 → ZMod 4) x₀ = TensorProduct.map LinearMap.id x₀ from rfl,
          ← TensorProduct.map_mul, ← TensorProduct.map_mul, hG]
        rfl
  · intro hinj
    let fC : C := ⟨f, f_mem⟩
    have h0 : canon (R := ZMod 4) {x₀} {x₀} (fC ⊗ₜ fC) = canon (R := ZMod 4) {x₀} {x₀} 0 := by
      rw [map_zero]
      simp only [canon, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Subalgebra.coe_val, TensorProduct.homTensorHomMap_apply]
      exact map_f
    have h1 := congrArg (TensorProduct.lift φ) (hinj h0)
    rw [TensorProduct.lift.tmul, map_zero] at h1
    have h2 : φ fC fC = 2 := by
      show β f * h (β f) = 2
      rw [beta_f]; decide
    rw [h2] at h1
    exact absurd h1 (by decide)
