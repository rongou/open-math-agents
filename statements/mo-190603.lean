import Mathlib

/-! # Torsors and twists of algebraic groups
https://mathoverflow.net/questions/190603

The commutative case, on an arbitrary site of definition (in particular the
fpqc site of the base). The hypotheses spell out the sheaf and local torsor
conditions in section language, using covering presieves.
-/

open CategoryTheory

namespace OMA.S_mo_190603

def EquivariantPerm {C : Type*} [Category C]
    (P : Cᵒᵖ ⥤ Type*) (G : Cᵒᵖ ⥤ GrpCat) (X : C)
    (act : ∀ Y : C, P.obj (Opposite.op Y) → G.obj (Opposite.op Y) → P.obj (Opposite.op Y)) :=
  { F : ∀ (Y : C), (Y ⟶ X) → Equiv.Perm (P.obj (Opposite.op Y)) //
    (∀ (Y Z : C) (f : Y ⟶ X) (r : Z ⟶ Y) (p : P.obj (Opposite.op Y)),
      P.map r.op (F Y f p) = F Z (r ≫ f) (P.map r.op p)) ∧
    (∀ (Y : C) (f : Y ⟶ X) (p : P.obj (Opposite.op Y)) (g : G.obj (Opposite.op Y)),
      F Y f (act Y p g) = act Y (F Y f p) g) }

theorem main :
    ∀ {C : Type} [Category C] (J : GrothendieckTopology C)
      (G : Cᵒᵖ ⥤ GrpCat) (P : Cᵒᵖ ⥤ Type)
      (act : ∀ Y : C, P.obj (Opposite.op Y) → G.obj (Opposite.op Y) → P.obj (Opposite.op Y)),
    (∀ Y (g h : G.obj (Opposite.op Y)), g * h = h * g) →
    (∀ Y p, act Y p 1 = p) →
    (∀ Y p g h, act Y (act Y p g) h = act Y p (g * h)) →
    (∀ Y Z (r : Z ⟶ Y) p g, P.map r.op (act Y p g) =
      act Z (P.map r.op p) (G.map r.op g)) →
    (∀ Y (p q : P.obj (Opposite.op Y)), ∃! g, act Y p g = q) →
    (∀ Y : C, ∃ S : Sieve Y, S ∈ J Y ∧
      ∀ (Z : C) (r : Z ⟶ Y), S r → Nonempty (P.obj (Opposite.op Z))) →
    (∀ (Y : C) (S : Sieve Y), S ∈ J Y →
      ∀ a : ∀ (Z : C) (r : Z ⟶ Y) (hr : S r), G.obj (Opposite.op Z),
      (∀ (Z W : C) (r : Z ⟶ Y) (t : W ⟶ Z) (hr : S r) (ht : S (t ≫ r)),
        G.map t.op (a Z r hr) = a W (t ≫ r) ht) →
      ∃! g : G.obj (Opposite.op Y), ∀ (Z : C) (r : Z ⟶ Y) (hr : S r),
        G.map r.op g = a Z r hr) →
    (∀ (Y : C) (S : Sieve Y), S ∈ J Y →
      ∀ p q : P.obj (Opposite.op Y),
      (∀ (Z : C) (r : Z ⟶ Y), S r → P.map r.op p = P.map r.op q) → p = q) →
    ∃ e : ∀ X : C, G.obj (Opposite.op X) ≃ EquivariantPerm P G X act,
      ∀ (X Y : C) (r : Y ⟶ X) (Z : C) (f : Z ⟶ Y)
        (g h : G.obj (Opposite.op X)) (p : P.obj (Opposite.op Z)),
      (e X g).val Z (f ≫ r) p = act Z p (G.map (f ≫ r).op g) ∧
      (e X g).val Z (f ≫ r) p = (e Y (G.map r.op g)).val Z f p ∧
      (e X (g * h)).val Z (f ≫ r) p =
        (e X g).val Z (f ≫ r) ((e X h).val Z (f ≫ r) p) := by
  sorry

end OMA.S_mo_190603
