import OMAStatements.S_mo_201108
import Mathlib

/-! Counterexample: `n = 1`, `f z = z ^ 2` (surjective, so its range `ℂ` is invariant under every
translation), lattice `ℤ + ℤ i` with the polarization `M = 1`. But `z ^ 2` is not affine. -/

open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  let f : ℂ → (Fin 1 → ℂ) := fun z _ => z ^ 2
  let v : Fin 2 → (Fin 1 → ℂ) := ![fun _ => 1, fun _ => Complex.I]
  have hf : Differentiable ℂ f := by
    rw [differentiable_pi]
    intro _
    exact differentiable_id.pow 2
  have hv : LinearIndependent ℝ v := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    exact ⟨hre, him⟩
  have hM : ∃ M : Matrix (Fin 1) (Fin 1) ℂ, M.PosDef ∧
      ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∀ ℓ' ∈ Submodule.span ℤ (Set.range v),
        ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m := by
    refine ⟨1, Matrix.PosDef.one, ?_⟩
    intro ℓ hℓ ℓ' hℓ'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hℓ
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hℓ'
    refine ⟨c 0 * d 1 - c 1 * d 0, ?_⟩
    simp [v, dotProduct, Fin.sum_univ_two, Matrix.one_mulVec, Complex.mul_im]
    ring
  have hrange : Set.range f = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w 0) (by norm_num : 0 < 2)
    refine ⟨z, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact hz
  have hinv : ∀ ℓ ∈ Submodule.span ℤ (Set.range v),
      (fun x => x + ℓ) '' Set.range f = Set.range f := by
    intro ℓ _
    rw [hrange, Set.image_univ]
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨y - ℓ, sub_add_cancel y ℓ⟩
  obtain ⟨a, b, hab⟩ := h 1 le_rfl f hf v hv hM hinv
  have e0 := congrFun (hab 0) 0
  have e1 := congrFun (hab 1) 0
  have e2 := congrFun (hab (-1)) 0
  simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 e2
  have : (2 : ℂ) = 0 := by linear_combination e1 + e2 - 2 * e0
  norm_num at this
