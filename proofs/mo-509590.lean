import OMAStatements.S_mo_509590
import Mathlib
open Set OMA.S_mo_509590

theorem OMA.solution : type_of% @OMA.S_mo_509590.main := by
  intro lo hi a b ha hb ied hied
  rintro ⟨criterion, hcriterion⟩
  have h : Viable (Icc (0 : ℝ) 2) ({0} : Set ℝ) (fun _ => 0) ied a b
      (fun _ => 0) (fun _ => 0) := by
    intro s l m n
    have b : m = 0 := n
    subst m
    refine ⟨fun _ => s, fun _ => 0, rfl, rfl, ?_⟩
    intro t ht
    exact ⟨l, rfl, hasDerivWithinAt_const .., by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)⟩
  have c : LocallyLipschitz (fun _ : ℝ × ℝ => (0 : ℝ)) := (LipschitzWith.const (0 : ℝ)).locallyLipschitz
  have d : LocallyLipschitz (fun _ : ℝ × ℝ => (1 : ℝ)) := (LipschitzWith.const (1 : ℝ)).locallyLipschitz
  have e : criterion := (hcriterion (fun _ : ℝ × ℝ => (0 : ℝ)) c).mp h
  have f : Viable (Icc (0 : ℝ) 2) ({0} : Set ℝ) (fun _ => 0) ied a b
      (fun _ => 0) (fun _ => (1 : ℝ)) :=
    (hcriterion (fun _ : ℝ × ℝ => (1 : ℝ)) d).mpr e
  obtain ⟨S, M, g, h, H⟩ := f 2 (by simp) 0 rfl
  have D : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun x : ℝ => S x - x) 0 (Ici 0) t := by
    intro t o
    have i := (H t o).2.2.1.fun_sub
      (hasDerivWithinAt_id t (Ici (0 : ℝ)))
    rw [sub_self] at i
    exact i
  have j := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t o => (D t o).differentiableWithinAt) (fun t o => by
      rw [(D t o).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ o)]; simp)
    (x := 0) (y := 1) (by simp) (by simp)
  have k := (H 1 (by norm_num)).1.2
  linarith
