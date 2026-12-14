import OMAStatements.S_mo_452511
import Mathlib
open CategoryTheory MonoidalCategory OMA.S_mo_452511

theorem OMA.solution : type_of% @OMA.S_mo_452511.main := by
  intro V M cv mv sv cl cm A H D
  let E : Ops H := ⟨fun x => (D.un _ _ _).symm (D.l x).hom, fun x y z => (D.un _ _ _).symm ((D.a _ _ x).inv ≫ (L A _).map (ev D x y) ≫ ev D y z)⟩
  have nice : Nice D E := by constructor <;> simp [E]
  have red {b : V} {x y : M} (p : b ⟶ h H x y) : T A p x ≫ ev D x y = D.un _ _ _ p := by simp [← D.par]
  have nat {b c : V} (p : b ⟶ c) {x y : M} (f : x ⟶ y) : T A p x ≫ (L A c).map f = (L A b).map f ≫ T A p y := ((A.map p).naturality f).symm
  have left {b : V} {x y z : M} (p : b ⟶ h H y z) : (D.a b _ x).hom ≫ D.un _ _ _ ((p ▷ h H x y) ≫ E.c x y z) = (L A b).map (ev D x y) ≫ D.un _ _ _ p := by
    rw [D.par, ← Category.assoc, D.a_nat_u, Category.assoc, nice.2, ← Category.assoc, nat, Category.assoc, red]
  have right {b : V} {x y z : M} (q : b ⟶ h H x y) : (D.a _ b x).hom ≫ D.un _ _ _ ((h H y z ◁ q) ≫ E.c x y z) = (L A _).map (D.un _ _ _ q) ≫ ev D y z := by
    rw [D.par, ← Category.assoc, D.a_nat_v, Category.assoc, nice.2, ← Category.assoc, ← Functor.map_comp, red]
  have je {x y : M} (u v : V) {f g : u ⊗ v ⟶ h H x y} (h : (D.a u v x).hom ≫ (D.un _ _ _) f = (D.a u v x).hom ≫ (D.un _ _ _) g) : f = g :=
    (D.un _ _ _).injective ((cancel_epi (D.a u v x).hom).mp h)
  refine ⟨E, ⟨nice, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    apply je
    rw [left, nice.1, D.l_nat, ← red, ← Category.assoc, D.tl]
  · intro x y
    apply je
    rw [right, nice.1, ← red, ← Category.assoc, D.tr]
  · intro x y z t
    apply je
    apply (cancel_epi (D.a _ _ ((L A _).obj x)).hom).mp
    rw [left, D.par, reassoc_of% D.pent _ _ _ x, right, ← Functor.map_comp_assoc, nice.2, Functor.map_comp, Category.assoc, reassoc_of% D.a_nat_x _ _ (ev D x y), nice.2]
  · intro u v x y z p q
    rw [MonoidalCategory.tensorHom_def, Category.assoc, D.par, ← Category.assoc, D.a_nat_u, Category.assoc, right, ← Category.assoc, nat, Category.assoc, red]
  · rintro ⟨i,c⟩ ⟨⟨hi,hc⟩, rest⟩
    congr
    · funext x; apply (D.un _ _ _).injective; exact (hi x).trans (nice.1 x).symm
    · funext x y z; apply je; exact (hc x y z).trans (nice.2 x y z).symm

