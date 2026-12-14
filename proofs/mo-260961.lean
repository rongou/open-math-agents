import OMAStatements.S_mo_260961
import Mathlib
open scoped Manifold ContDiff
open OMA.S_mo_260961
section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (F : Diffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) M M ∞) {s : E n → M} (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ s)
include hs
lemma C (g : Tensor n M) : coeff (pb F g) s = coeff g (F ∘ s) := by
  funext y i j
  simp [coeff, pb, mfderiv_comp y (F.contMDiff.mdifferentiable (by decide) _) (hs.mdifferentiable (by decide) _)]
  rfl
lemma R (x) (hx : Function.Bijective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) s x)) : Function.Bijective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) (F ∘ s) x) := by
  rw [mfderiv_comp x (F.contMDiff.mdifferentiable (by decide) _) (hs.mdifferentiable (by decide) _)]
  exact (F.mfderivToContinuousLinearEquiv (by simp) (s x)).bijective.comp hx
end
theorem OMA.solution : type_of% @OMA.S_mo_260961.main := by
  intro n M _ _ _ _ g _ _ F
  constructor
  · intro h s hS x hx v hv
    rw [C F hS]
    exact h _ (F.contMDiff.comp hS) x (R F hS x hx) v hv
  · intro h s hS x hx v hv
    have hT := F.symm.contMDiff.comp hS
    have hh := h _ hT x (R F.symm hS x hx) v hv
    rwa [C F hT, ← Function.comp_assoc, show ⇑F ∘ ⇑F.symm = id from funext F.apply_symm_apply, Function.id_comp] at hh
