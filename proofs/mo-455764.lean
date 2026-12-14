import OMAStatements.S_mo_455764
import Mathlib

open scoped TensorProduct
open MulOpposite

theorem OMA.solution : type_of% @OMA.S_mo_455764.main := by
  intro K A _ _ _ φ hφ
  let J := Ideal.span (Set.range (fun a : A => (1 : A) ⊗ₜ[K] op a - a ⊗ₜ[K] (1 : Aᵐᵒᵖ)))
  have reduce (t : TensorProduct K A Aᵐᵒᵖ) : t - (φ t 1) ⊗ₜ[K] (1 : Aᵐᵒᵖ) ∈ J := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h := Ideal.mul_mem_left J (a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (Ideal.subset_span (Set.mem_range_self b.unop))
      simpa [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, hφ] using h
    | add t s ht hs =>
      simpa only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, add_sub_add_comm] using J.add_mem ht hs
  have hJ (t : TensorProduct K A Aᵐᵒᵖ) : t ∈ J ↔ φ t 1 = 0 := by
    constructor
    · intro ht
      induction ht using Submodule.span_induction with
      | mem x hx => obtain ⟨a,rfl⟩ := hx; simp [hφ]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    · intro h
      simpa [h] using reduce t
  refine ⟨hJ, fun t => ⟨fun ht s => (hJ _).2 (by simp [show φ t = 0 from ht]),
    fun ht => LinearMap.ext fun x => by simpa [Module.End.mul_apply, hφ] using (hJ _).1 (ht (x ⊗ₜ[K] (1 : Aᵐᵒᵖ)))⟩⟩
