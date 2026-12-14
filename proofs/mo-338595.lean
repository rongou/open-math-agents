import OMAStatements.S_mo_338595

open OMA.S_mo_338595
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_338595.main := by
  intro X _ G _ P Q o conn p q hol
  classical
  let c : ∀ y, o ⟶ y := fun y => (conn y).some
  let α := Equiv.ofBijective (P.act p) (P.principal p)
  let β := Equiv.ofBijective (Q.act q) (Q.principal q)
  let φ : P.F o ≃ Q.F o := α.symm.trans β
  have hα : ∀ b, P.act p (α.symm b) = b := fun b => α.apply_symm_apply b
  have hφ : ∀ g, φ (P.act p g) = Q.act q g := by
    intro g
    show β (α.symm (α g)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hφe : ∀ b g, φ (P.act b g) = Q.act (φ b) g := by
    intro b g
    rw [← hα b, P.assoc, hφ, hφ, Q.assoc]
  have hφl : ∀ (l : o ⟶ o) b, φ (P.move l b) = Q.move l (φ b) := by
    intro l b
    have hp : P.move l p = P.act p (α.symm (P.move l p)) := (hα _).symm
    have hq : Q.move l q = Q.act q (α.symm (P.move l p)) := (hol l _).1 hp
    rw [← hα b, P.equivariant, hp, P.assoc, hφ, hφ, Q.equivariant, hq, Q.assoc]
  have Pmm : ∀ {x y : X} (f : x ⟶ y) a, P.move (Groupoid.inv f) (P.move f a) = a := by
    intro x y f a
    rw [← P.comp, Groupoid.comp_inv]
    exact P.ident a
  have Pmm' : ∀ {x y : X} (f : x ⟶ y) a, P.move f (P.move (Groupoid.inv f) a) = a := by
    intro x y f a
    rw [← P.comp, Groupoid.inv_comp]
    exact P.ident a
  have Qmm' : ∀ {x y : X} (f : x ⟶ y) a, Q.move f (Q.move (Groupoid.inv f) a) = a := by
    intro x y f a
    rw [← Q.comp, Groupoid.inv_comp]
    exact Q.ident a
  let e : ∀ y, P.F y ≃ Q.F y := fun y =>
    (P.move (Groupoid.inv (c y))).trans (φ.trans (Q.move (c y)))
  have he : ∀ y a, e y a = Q.move (c y) (φ (P.move (Groupoid.inv (c y)) a)) := fun _ _ => rfl
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [he, hφl, ← P.unit p, hφ, Q.unit, Qmm']
  · intro y a g
    rw [he, he, P.equivariant, hφe, Q.equivariant]
  · intro x y a b
    rw [he, he]
    have hb : b = P.move (c x) (P.move (Groupoid.inv (c x)) b) := (Pmm' _ _).symm
    conv_lhs => rw [hb, ← P.comp, ← P.comp]
    rw [hφl, ← Q.comp, ← Q.comp]
    congr 1
    · simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  · rintro e' ⟨h1, h2, h3⟩
    funext y
    ext a
    rw [he]
    have ha : a = P.move (c y) (P.move (Groupoid.inv (c y)) a) := (Pmm' _ _).symm
    conv_lhs => rw [ha, h3]
    congr 1
    rw [← hα (P.move (Groupoid.inv (c y)) a), h2, h1, hφ]
