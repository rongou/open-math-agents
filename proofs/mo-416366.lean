import OMAStatements.S_mo_416366

namespace OMA.Helper
open CategoryTheory OMA.S_mo_416366

theorem retract_closed {C : Type*} [Category C] (S : SpectralData C) (P : C → Prop)
    (hiso : ∀ {A B}, (A ≅ B) → P A → P B)
    (hcol : ∀ j, (∀ i, P (S.obj j i)) → P (S.hcol j)) {A B : C} (h : Retract A B) (hB : P B) :
    P A := by
  set e : B ⟶ B := h.r ≫ h.i with he
  have hee : e ≫ e = e := by
    simp only [he, Category.assoc]; rw [← Category.assoc h.i, h.retract, Category.id_comp]
  have hc : ∀ k, e ≫ S.inc e k = e ≫ S.inc e 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, ← S.step e k, ← Category.assoc, hee]
  have hk : ∀ k, S.inc e k = e ≫ S.inc e 0 := by
    intro k; rw [← S.step e k, hc]
  have hp : e ≫ h.r = h.r := by
    simp only [he, Category.assoc, h.retract, Category.comp_id]
  obtain ⟨f, hf⟩ := S.lift e h.r hp
  let g : A ⟶ S.hcol (S.tel e) := h.i ≫ S.inc e 0
  have hgf : g ≫ f = 𝟙 A := by
    simp only [g, Category.assoc, hf, h.retract]
  have hfg : ∀ k, S.inc e k ≫ f ≫ g = S.inc e k := by
    intro k
    rw [← Category.assoc, hf, hk k]
    simp only [g, he, Category.assoc]
  have hfiso : IsIso f := by
    apply S.whitehead
    intro n
    constructor
    · intro x y hxy
      obtain ⟨k, a, rfl⟩ := S.represented e n x
      obtain ⟨k', b, rfl⟩ := S.represented e n y
      have h1 := congrArg ((S.piS n).map g) hxy
      simp only [← FunctorToTypes.map_comp_apply] at h1
      rw [Category.assoc, Category.assoc, hfg, hfg] at h1
      exact h1
    · intro y
      refine ⟨(S.piS n).map g y, ?_⟩
      rw [← FunctorToTypes.map_comp_apply, hgf, FunctorToTypes.map_id_apply]
  have hT : P (S.hcol (S.tel e)) := hcol _ (fun i => hiso (Classical.choice (S.stages e i)).symm hB)
  exact hiso (asIso f) hT

end OMA.Helper

open CategoryTheory OMA.S_mo_416366 in
theorem OMA.solution : type_of% @OMA.S_mo_416366.main := by
  intro C _ S P hiso hend hcol X
  have hfin : ∀ A, S.finite A → P A := by
    intro A hA
    let W := S.wedge A S.sphere
    have hW : S.finite W := S.wedge_fin hA S.sphere_fin
    have h1 : Retract A ((S.smash.obj (S.dual.obj (Opposite.op S.sphere))).obj A) :=
      Retract.ofIso (S.unitIso A).symm
    have h2 := (S.left A S.sphere).map (S.smash.obj (S.dual.obj (Opposite.op S.sphere)))
    have h3 := ((S.right A S.sphere).op).map S.dual
    have h4 := h3.map (S.smash.flip.obj W)
    exact OMA.Helper.retract_closed S P hiso hcol (h1.trans (h2.trans h4)) (hend W hW)
  obtain ⟨j, hj, ⟨iso⟩⟩ := S.density X
  exact hiso iso (hcol j (fun i => hfin _ (hj i)))
