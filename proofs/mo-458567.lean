import OMAStatements.S_mo_458567
import Mathlib
open OMA.S_mo_458567
private theorem same (f g : G) (h : f.val 0 = g.val 0) : (Quot.mk _ f : H) = Quot.mk _ g := by
  obtain ⟨F,cF,aF,bF,_⟩ := f.property
  obtain ⟨J,cJ,aJ,bJ,_⟩ := g.property
  let k : T ≃ₜ T := Homeomorph.addLeft (f.val 0)
  have aux (u : G) (P : unitInterval → T ≃ₜ T) (hc : Continuous (fun p : unitInterval × T => P p.1 p.2)) (a : P 0 = Homeomorph.refl T) (b : P 1 = u.val) (eq : u.val 0 = f.val 0) : Iso k u.val true := by
    refine ⟨fun t => (P t).trans (Homeomorph.addLeft (f.val 0 - P t 0)), ?_, ?_, ?_, ?_⟩
    · exact (continuous_const.sub (hc.comp (continuous_fst.prodMk continuous_const))).add hc
    · ext x <;> simp [a,k]
    · ext x <;> simp [b,eq]
    · intro _ t; simp [k]
  have hg := aux g J cJ aJ bJ h.symm
  have hk : Iso (Homeomorph.refl T) k false := by
    refine ⟨fun t => Homeomorph.addLeft (F t 0), ?_, ?_, ?_, by simp⟩
    · exact (cF.comp (continuous_fst.prodMk continuous_const)).add continuous_snd
    · ext x <;> simp [aF]
    · simp [bF,k]
  let v : G := ⟨k,hk⟩
  exact (Quot.sound (aux f F cF aF bF rfl)).symm.trans (Quot.sound (a := v) hg)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458567.main) := by
  rintro ⟨e,he⟩
  obtain ⟨f,hf⟩ := Quot.exists_rep (e.symm (0,0))
  obtain ⟨g,hg⟩ := Quot.exists_rep (e.symm (1,0))
  have a := he f
  have b := he g
  rw [hf,e.apply_symm_apply] at a
  rw [hg,e.apply_symm_apply] at b
  have p : proj (0,0) = proj (1,0) := by
    simp [proj]
    exact ((AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, one_zsmul _⟩).symm
  have z := congrArg e (same f g (a.symm.trans (p.trans b)))
  rw [hf,hg,e.apply_symm_apply,e.apply_symm_apply] at z
  have := congrArg Prod.fst z
  norm_num at this

