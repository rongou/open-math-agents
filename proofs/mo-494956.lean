import OMAStatements.S_mo_494956

open scoped IsMulCommutative

namespace OMA.S_mo_494956

/-- A relation between right multiplications with left coefficients in the division ring
can be shortened by normalizing one coefficient and taking commutators. -/
private theorem rightMultiplication_independent_coefficients
    {D : Type*} [DivisionRing D] {ι : Type*} {v : ι → D}
    (hv : LinearIndependent (Subring.center D) v)
    (s : Finset ι) (a : ι → D)
    (ha : ∀ x : D, ∑ j ∈ s, a j * (x * v j) = 0) :
    ∀ i ∈ s, a i = 0 := by
  classical
  revert a
  refine Finset.strongInductionOn s ?_
  intro s ih a ha i hi
  by_contra hai
  let b : ι → D := fun j => (a i)⁻¹ * a j
  have hbi : b i = 1 := inv_mul_cancel₀ hai
  have hb (x : D) : ∑ j ∈ s, b j * (x * v j) = 0 := by
    simp only [b, mul_assoc, ← Finset.mul_sum, ha x, mul_zero]
  have hcomm (y : D) :
      ∀ j ∈ s.erase i, y * b j - b j * y = 0 := by
    refine ih (s.erase i) (Finset.erase_ssubset hi) _ ?_
    intro x
    have hsum : ∑ j ∈ s, (y * b j - b j * y) * (x * v j) = 0 := calc
      _ = y * (∑ j ∈ s, b j * (x * v j)) - ∑ j ∈ s, b j * ((y * x) * v j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [sub_mul, mul_assoc]
      _ = 0 := by rw [hb, hb, mul_zero, sub_zero]
    rw [← Finset.sum_erase_add _ _ hi,
      hbi, mul_one, one_mul, sub_self, zero_mul, add_zero] at hsum
    exact hsum
  let c (j : ι) : Subring.center D :=
    if hj : j ∈ s then ⟨b j, Subring.mem_center_iff.mpr fun y => by
      by_cases hji : j = i
      · subst j
        rw [hbi, mul_one, one_mul]
      · exact sub_eq_zero.mp (hcomm y j (Finset.mem_erase.mpr ⟨hji, hj⟩))⟩
    else 0
  have hc : ∑ j ∈ s, c j • v j = 0 := by
    rw [← hb 1]
    apply Finset.sum_congr rfl
    intro j hj
    change (c j : D) * v j = b j * (1 * v j)
    simp [c, hj]
  have hci : c i = 0 := linearIndependent_iff'.mp hv s c hc i hi
  have hz : b i = 0 := by
    simpa [c, hi] using congrArg (fun z : Subring.center D => (z : D)) hci
  exact one_ne_zero (hbi.symm.trans hz)

private theorem finite_center_of_finite_subfield
    {D : Type*} [DivisionRing D] (F : Subfield D) [IsMulCommutative F]
    [Module.Finite F D] : Module.Finite (Subring.center D) D := by
  classical
  let B := Module.Free.chooseBasis (Subring.center D) D
  have h : LinearIndependent F (fun i => LinearMap.mulRight F (B i)) := by
    refine linearIndependent_iff'.mpr fun s a ha i hi => ?_
    apply Subtype.ext
    apply rightMultiplication_independent_coefficients B.linearIndependent s
      (fun j => (a j : D)) _ i hi
    intro x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mulRight_apply,
      Subfield.smul_def, smul_eq_mul, LinearMap.zero_apply] using
      DFunLike.congr_fun ha x
  let _ := h.finite
  exact Module.Finite.of_basis B

private theorem finite_center_of_finite_opposite_center
    {D : Type*} [DivisionRing D] [Module.Finite (Subring.center Dᵐᵒᵖ) Dᵐᵒᵖ] :
    Module.Finite (Subring.center D) D := by
  let e := (Subring.centerToMulOpposite (R := D)).symm
  let f : Dᵐᵒᵖ →ₛₗ[e.toRingHom] D :=
    { (MulOpposite.opAddEquiv : D ≃+ Dᵐᵒᵖ).symm with
      map_smul' := fun c x => by
        change x.unop * (c : Dᵐᵒᵖ).unop = (e c : D) * x.unop
        have h : (e c : D) = (c : Dᵐᵒᵖ).unop :=
          congrArg (fun z : Subring.center Dᵐᵒᵖ => (z : Dᵐᵒᵖ).unop) (e.symm_apply_apply c)
        rw [← h]
        exact Subring.mem_center_iff.mp (e c).property _ }
  exact Module.Finite.of_surjective f MulOpposite.unop_surjective

end OMA.S_mo_494956

open OMA.S_mo_494956 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_494956.main) := by
  rintro ⟨_, _, D, d, F, hF, hfin, hinf⟩
  let _ : DivisionRing D := d
  let _ : IsMulCommutative F := hF.1
  apply hinf
  rcases hfin with ⟨h, _⟩ | ⟨h, _⟩
  · exact finite_center_of_finite_subfield F
  · let _ : IsMulCommutative (oppositeSubfield F) := IsMulCommutative.of_comm fun x y => by
      apply Subtype.ext
      apply MulOpposite.unop_injective
      exact congrArg (fun z : F => (z : D))
        (mul_comm' (⟨(y : Dᵐᵒᵖ).unop, y.property⟩ : F) ⟨(x : Dᵐᵒᵖ).unop, x.property⟩)
    let _ := finite_center_of_finite_subfield (oppositeSubfield F)
    exact finite_center_of_finite_opposite_center
