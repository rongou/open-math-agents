import OMAStatements.S_mo_212525
import Mathlib
open OMA.S_mo_212525
theorem OMA.solution : type_of% @OMA.S_mo_212525.main := by
  let R (ι : Type) : (ι → ℂ) ≃ₗ[ℝ] (ι × Bool → ℝ) := ⟨⟨⟨realify, fun x y => by funext ⟨i, k⟩; cases k <;> rfl⟩, fun a x => by funext ⟨i, k⟩; cases k <;> simp [realify]⟩, unpack, fun z => by ext i <;> rfl, fun Y => by funext ⟨i, k⟩; cases k <;> rfl⟩
  have n (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have d {ι : Type} [Fintype ι] (x y : ι → ℂ) : rSq (R ι x) (R ι y) = cSq x y := by
    simp [rSq, cSq, Fintype.sum_prod_type, n, R, realify, add_comm]
  have r (N L : ℕ) e b (X : Fin N × Fin L → ℂ) : realError e b (realify X) = dataError e b X := by
    simp [realError, dataError, n, realify, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, sub_eq_add_neg]
  refine ⟨fun ι _ f x z => ?_, fun h => by have := isMinOn_iff.1 h 0 trivial; norm_num [cSq] at this, fun ι _ => ⟨R ι, fun _ => rfl, d, fun f => ⟨⟨fun h => by simpa [Function.comp_def] using h.comp_linearMap (R ι).toLinearMap, fun h => h.comp_linearMap (R ι).symm.toLinearMap⟩, fun S γ x z => by simp only [isMinOn_iff, Set.forall_mem_image, LinearEquiv.symm_apply_apply, d]⟩, by simp⟩, fun N L e b δ X => ?_⟩
  · simp only [isMinOn_iff, Set.mem_univ, true_implies, add_le_add_iff_left, cSq]
    refine ⟨fun h => funext fun i => ?_, by rintro rfl w; simp; positivity⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖x i - z i‖)).1 (le_antisymm (by have := h x; simp at this; linarith) (by positivity)) i (by simp)
    simp_all [sub_eq_zero, eq_comm]
  · rw [r, isMinOn_iff, isMinOn_iff]
    have u (W : Fin N × Fin L → ℂ) : unpack (realify W) = W := (R _).symm_apply_apply W
    simp only [Set.mem_setOf_eq, Function.comp, u]
    refine and_congr_right fun _ => ⟨fun h Y hY => ?_, fun h W hW => by simpa [R, u] using h (R _ W) (by rwa [← r] at hW)⟩
    have := r N L e b (unpack Y)
    rw [show realify (unpack Y) = Y from (R _).apply_symm_apply Y] at this
    simpa [R] using h (unpack Y) (this ▸ hY)
