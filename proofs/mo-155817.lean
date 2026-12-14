import OMAStatements.S_mo_155817
import Mathlib
open CategoryTheory OMA.S_mo_155817

theorem OMA.solution : type_of% @OMA.S_mo_155817.main := by
  intro A B F G H
  constructor
  · rintro ⟨T,h,e₀,e₁⟩
    have nat {X Y : D} (k : X ⟶ Y) (a : A.obj X) (t : sq ⟶ X) :
        H Y (A.map k a) (t ≫ k) = B.map k (H X a t) := by
      rw [← h X a t, ← h Y (A.map k a) (t ≫ k)]
      exact congrArg (fun s : (cyl A).obj X ⟶ B.obj Y => s (a,t)) (T.naturality k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p p' q f a t
      exact nat (X := (p,q)) (Y := (p',q)) (f,𝟙 q) a t
    · intro p q q' g a t
      exact nat (X := (p,q)) (Y := (p,q')) (𝟙 p,g) a t
    · intro X a
      exact (h X a (vertex 0 X)).symm.trans (e₀ X a)
    · intro X a
      exact (h X a (vertex 1 X)).symm.trans (e₁ X a)
  · rintro ⟨u,v,h₀,h₁⟩
    refine ⟨⟨fun X => ↾fun x => H X x.1 x.2, ?_⟩,
      (fun X a t => rfl), h₀, h₁⟩
    rintro ⟨p,q⟩ ⟨p',q'⟩ ⟨f,g⟩
    ext ⟨a,t⟩
    let l : (p,q) ⟶ (p',q) := (f,𝟙 q)
    let r : (p',q) ⟶ (p',q') := (𝟙 p',g)
    have eqn : (f,g) = l ≫ r := by simp [l,r]
    change H _ (A.map (f,g) a) (t ≫ (f,g)) = B.map (f,g) (H _ a t)
    rw [eqn, Functor.map_comp_apply, Functor.map_comp_apply, ← Category.assoc]
    exact (v _ _ _ g (A.map l a) (t ≫ l)).trans
      (congrArg (B.map r) (u _ _ _ f a t))
