import OMAStatements.S_mo_236421
import Mathlib
open OMA.S_mo_236421
theorem OMA.solution : type_of% @OMA.S_mo_236421.main := by
  intro n p _ _ M _ _ _ _ _ N A hhol hcomp hinj x w
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (A x (chartAt (V n) x x)).toLinearMap (LinearMap.ker_eq_bot.mpr (hinj x))
  let B := w.compContinuousLinearMap L.toContinuousLinearMap
  refine ⟨fun a z => B.compContinuousLinearMap (A a z), ⟨?_, ?_⟩, ?_⟩
  · intro a v
    change DifferentiableOn ℂ (fun z => B.toContinuousMultilinearMap (fun i => A a z (v i))) _
    have hf : Differentiable ℂ B.toContinuousMultilinearMap := fun z => (B.toContinuousMultilinearMap.hasFDerivAt z).differentiableAt
    exact hf.comp_differentiableOn (differentiableOn_pi.mpr fun i => hhol a (v i))
  · intro a b y ha hb v
    change B (fun i => A a _ (v i)) = B (fun i => A b _ (D a b y (v i)))
    simp only [hcomp a b y ha hb]
  · ext v
    change w (fun i => L (A x _ (v i))) = w v
    congr 1
    funext i
    exact DFunLike.congr_fun hL (v i)
