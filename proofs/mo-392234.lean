import OMAStatements.S_mo_392234
import Mathlib
open OMA.S_mo_392234 Polynomial
private theorem constantM (m : Morph) (h : ∀ z, m.val z ≠ none) : ∀ z, m.val z = m.val none := by
  have hn (z : P) : form m.d m.b z ≠ 0 := by intro he; exact h z (by simp [Morph.val, he])
  have hd : m.b.degree = 0 := by
    by_contra hh
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root m.b hh
    exact hn (some z) hz
  have hb : m.b.natDegree = 0 := natDegree_eq_of_degree_eq_some (by simpa using hd)
  have dd : m.d = 0 := by
    by_contra hh
    exact hn none (coeff_eq_zero_of_natDegree_lt (by omega : m.b.natDegree < m.d))
  have ha := eq_C_of_natDegree_eq_zero (show m.a.natDegree = 0 by have := m.ha; omega)
  have hc := eq_C_of_natDegree_eq_zero hb
  intro z; cases z with
  | none => rfl
  | some z => simp only [Morph.val, dd, form]; conv_lhs => rw [ha, hc]; simp
private noncomputable def identityM : Morph := ⟨1,X,1,by simp, by simp, by intro z; cases z <;> simp [form]⟩
private noncomputable def constM (t : ℂ) : Morph := ⟨0,C t,1,by simp,by simp,by intro z; cases z <;> simp [form]⟩
private theorem iv (z : P) : identityM.val z = z := by cases z <;> simp [identityM,Morph.val,form,coeff_one]
private theorem cv (t : ℂ) (z : P) : (constM t).val z = some t := by cases z <;> simp [constM,Morph.val,form]
theorem OMA.solution : type_of% @OMA.S_mo_392234.main := by
  constructor
  · intro z t h
    have ht : t ≠ 0 := by intro e; subst t; simp at h; nlinarith [sq_nonneg ‖z‖]
    refine ⟨identityM,constM t,?_,⟨none,some 0,?_⟩,some z,?_⟩
    · intro u; simp [iv,cv,surface,ht]
    · simp [iv,cv]
    · simp [iv,cv]
  · refine ⟨?_,?_⟩
    · rintro q ⟨f,g,h,_,z,rfl⟩; exact h z
    · intro sub
      obtain ⟨f,g,h,⟨u,v,hn⟩,z,hz⟩ := sub (show (some 0,some 0) ∈ surface by simp [surface])
      have cg := constantM g (fun i => (h i).1)
      have gg (i : P) : g.val i = some 0 := (cg i).trans ((cg z).symm.trans (congrArg Prod.snd hz))
      have cf := constantM f (by intro i hi; exact (h i).2 (Prod.ext hi (gg i)))
      exact hn (Prod.ext ((cf u).trans (cf v).symm) ((cg u).trans (cg v).symm))
