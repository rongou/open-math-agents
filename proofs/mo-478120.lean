import OMAStatements.S_mo_478120
import Mathlib
open Module LinearMap OMA.S_mo_478120
theorem OMA.solution : type_of% @OMA.S_mo_478120.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ ι _ b r s
  have hk : (constraints b r s).ker = Intertwiner r s := by
    ext f
    refine ⟨fun h a x => LinearMap.congr_fun (b.ext (f₁ := f ∘ₗ applyₗ x ∘ₗ r.toLinearMap) (f₂ := applyₗ (f x) ∘ₗ s.toLinearMap) fun i => sub_eq_zero.1 (congrArg (fun z => z i x) h)) a, fun h => mem_ker.2 ?_⟩
    ext i x
    exact sub_eq_zero.2 (h (b i) x)
  have := (constraints b r s).finrank_range_add_finrank_ker
  rw [hk, finrank_linearMap] at this
  omega

