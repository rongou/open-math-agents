import OMAStatements.S_mo_470427
import Mathlib
open scoped TensorProduct
open OMA.S_mo_470427
theorem OMA.solution : type_of% @OMA.S_mo_470427.main := by
  intro k A S _ _ _ _ _ _ _ _ _ _ i j e he _ hn hs
  refine hn (isNoetherian_iff.2 ((InvImage.wf (fun I : Submodule (Env k A) (Env k A) => Submodule.span S (j '' I)) (isNoetherian_iff.1 hs)).mono fun I J h => lt_of_le_not_ge (Submodule.span_mono (Set.image_mono h.le)) fun h' => h.not_ge fun u hu => ?_))
  let Q := J.restrictScalars k
  let p := (Q.mkQ.lTensor A).comp e.symm.toLinearMap
  have hp a y : p (i a * j y) = a ⊗ₜ[k] Q.mkQ y := by simp [p, ← he]
  have H : ∀ s : S, p (s * j u) = 0 := by
    refine Submodule.span_induction (p := fun x _ => ∀ s : S, p (s * x) = 0) ?_ (by simp) (fun x y _ _ hx hy s => by simp [mul_add, hx, hy]) (fun a x _ hx s => by simpa [smul_eq_mul, ← mul_assoc] using hx (s * a)) (h' (Submodule.subset_span ⟨u, hu, rfl⟩))
    rintro _ ⟨y, hy, rfl⟩ s
    obtain ⟨z, rfl⟩ := e.surjective s
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp [add_mul, hx, hz]
    | tmul a v => rw [he, mul_assoc, ← map_mul, hp, show Q.mkQ (v * y) = 0 from (Submodule.Quotient.mk_eq_zero Q).2 (J.smul_mem v hy), TensorProduct.tmul_zero]
  have hh := H (i 1)
  rw [hp] at hh
  exact (Submodule.Quotient.mk_eq_zero Q).1 ((Module.FaithfullyFlat.one_tmul_eq_zero_iff k _ (A := A) (Q.mkQ u)).1 hh)
