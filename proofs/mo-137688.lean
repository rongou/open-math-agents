import OMAStatements.S_mo_137688
import Mathlib
open CategoryTheory OMA.S_mo_137688
namespace OMA.M137688
structure Obj (I : Type) (s : I → Type) where idx : I
instance {I} {s : I → Type} : Category (Obj I s) where
  Hom x y := s x.idx → s y.idx
  id _ := id
  comp f g := g ∘ f
def D {I J} (s : I → Type) (t : J → Type) : Dist (Obj I s) (Obj J t) where
  val x y := s x.idx → t y.idx
  act f g p := g ∘ p ∘ f
  ident _ := rfl
  comp _ _ _ _ _ := rfl
def C {I J} (s : I → Type) (t : J → Type) (j : J) (i : ∀ x, s x → t j) (r : ∀ x, t j → s x) (hr : ∀ x a, r x (i x a) = a) : CompositeHom (D s t) (D t s) where
  pair p q := q ∘ p
  natural _ _ _ _ := rfl
  slide _ _ _ := rfl
  univ x y T d hd := by
    let b : Obj J t := ⟨j⟩
    let u : (x ⟶ y) → T := fun f => d b (i x.idx) (f ∘ r x.idx)
    refine ⟨u, fun c p q => by have h := @hd b c (p ∘ r x.idx) (i x.idx) q; change d c (fun a => p (r x.idx (i x.idx a))) q = u (q ∘ p) at h; simpa only [hr] using h.symm, ?_⟩
    intro v hv; funext f
    have h := hv b (i x.idx) (f ∘ r x.idx)
    change v (fun a => f (r x.idx (i x.idx a))) = u f at h; simpa only [hr] using h
def s (_ : Bool) := Bool
def t : Bool → Type | false => Bool | true => Fin 1
def i : ∀ x, t x → Bool | false => id | true => fun _ => false
def r : ∀ x, Bool → t x | false => id | true => fun _ => ⟨0, by decide⟩
theorem noiso (e : (⟨false⟩ : Obj Bool t) ≅ ⟨true⟩) : False := by
  have h := e.hom_inv_id
  have h₁ := congrFun (show e.inv ∘ e.hom = id from h) false
  have h₂ := congrFun (show e.inv ∘ e.hom = id from h) true
  have eq : e.hom false = e.hom true := Subsingleton.elim (α := Fin 1) _ _
  change e.inv (e.hom false) = false at h₁
  change e.inv (e.hom true) = true at h₂
  rw [eq, h₂] at h₁
  contradiction
end OMA.M137688
open OMA.M137688
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137688.main) := by
  intro H
  obtain ⟨e⟩ := H (Obj Bool s) (Obj Bool t) (D s t) (D t s) (C s t false (fun _ => id) (fun _ => id) (by intros; rfl)) (C t s false i r (by intro x a; cases x; exact rfl; exact Subsingleton.elim (α := Fin 1) _ _))
  let k : e.inverse.obj ⟨false⟩ ≅ e.inverse.obj ⟨true⟩ := { hom := id, inv := id, hom_inv_id := rfl, inv_hom_id := rfl }
  exact noiso ((e.counitIso.app ⟨false⟩).symm ≪≫ e.functor.mapIso k ≪≫ e.counitIso.app ⟨true⟩)
