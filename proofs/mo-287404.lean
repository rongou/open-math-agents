import OMAStatements.S_mo_287404
import Mathlib
open scoped Manifold ContDiff
open Function

theorem OMA.solution : type_of% @OMA.S_mo_287404.main := by
  intro E F H K M N _ _ _ _ _ _ _ _ I J _ _ _ _ V A h hA hh hz ha hv
  let π : M × N → M := fun p => A (-h p.2,p.1)
  let e : (M × N) ≃ (M × N) :=
    { toFun := fun p => (π p,p.2)
      invFun := fun p => (A (h p.2,p.1),p.2)
      left_inv := by intro p; simp [π,ha,hz]
      right_inv := by intro p; simp [π,ha,hz] }
  have hπ : ContMDiff (I.prod J) I ∞ π := hA.comp (((hh.comp contMDiff_snd).neg).prodMk contMDiff_fst)
  refine ⟨π,e,hπ,hπ.prodMk contMDiff_snd, (hA.comp ((hh.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd, fun _ => rfl, ?_⟩
  intro p
  obtain ⟨w, hw⟩ := hv p
  let g : N → M × N := fun y => (A (h y - h p.2,p.1), y)
  have hg : ContMDiff J (I.prod J) ∞ g := (hA.comp ((hh.sub contMDiff_const).prodMk contMDiff_const)).prodMk contMDiff_id
  have hp : g p.2 = p := by simp [g,hz]
  have hc : π ∘ g = fun _ => π p := by
    funext y; simp [π,g,ha,sub_eq_add_neg,← add_assoc]
  have hd := mfderiv_comp p.2 (hπ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [hc, mfderiv_const] at hd
  have he := DFunLike.congr_fun hd w
  change 0 = mfderiv (I.prod J) I π (g p.2) (mfderiv J (I.prod J) g p.2 w) at he
  rw [hw]
  rw [hp] at he
  exact he.symm

