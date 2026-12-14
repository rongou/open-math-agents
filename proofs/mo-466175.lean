import OMAStatements.S_mo_466175
import Mathlib
namespace OMA.S_mo_466175
universe u
variable {F A B : Type u} [Field F] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
private lemma evgen (x : Aˣ) : Units.map (ev (F:=F) x).toMonoidHom (gen (1:ℤ)) = x := by
  apply Units.ext
  change AddMonoidAlgebra.lift F A ℤ _ (AddMonoidAlgebra.of F ℤ _) = _
  rw [AddMonoidAlgebra.lift_of]; simp
private lemma lex {f g : L F →ₐ[F] A} (h : f (gen (F:=F) (1:ℤ) : L F) = g (gen (F:=F) (1:ℤ) : L F)) : f = g := by
  exact (AddMonoidAlgebra.lift F A ℤ).symm.injective (MonoidHom.ext_mint h)
private lemma post (f : A →ₐ[F] B) (x : Aˣ) : f.comp (ev x) = ev (Units.map f.toMonoidHom x) := by
  exact lex ((congrArg (fun z : Aˣ => f (z : A)) (evgen x)).trans (congrArg Units.val (evgen (Units.map f.toMonoidHom x))).symm)
private noncomputable def subst (x y : Aˣ) : D F →ₐ[F] A := AddMonoidAlgebra.lift F A (ℤ × ℤ)
  { toFun := fun n => ((x ^ n.toAdd.1 * y ^ n.toAdd.2 : Aˣ) : A), map_one' := by simp, map_mul' := by intros; simp [zpow_add]; ring }
private lemma subgen (x y : Aˣ) (m : ℤ × ℤ) : Units.map (subst (F:=F) x y).toMonoidHom (gen m) = x^m.1*y^m.2 := by
  apply Units.ext; simp [subst, gen]
private lemma cext {G : Points F} {c d : Cochar G} (h : c.hom = d.hom) : c = d := by cases c; cases d; congr
end OMA.S_mo_466175
open OMA.S_mo_466175 in
theorem OMA.solution : type_of% @OMA.S_mo_466175.main := by
  intro F _ G
  letI := G.grp
  let t : (L F)ˣ := gen (1:ℤ)
  let X : (D F)ˣ := gen ((1,0):ℤ × ℤ)
  let Y : (D F)ˣ := gen ((0,1):ℤ × ℤ)
  have build (p : G.obj (L F)) (h : G.map (ev (X*Y)) p = G.map (ev X) p * G.map (ev Y) p) : ∀ (A : Type _) [CommRing A] [Algebra F A] (x y : Aˣ), G.map (ev (x*y)) p = G.map (ev x) p * G.map (ev y) p := by
    intro A _ _ x y
    have e := congrArg (G.map (subst x y)) h
    simp only [map_mul, G.comp, post, X, Y, subgen] at e
    simpa using e
  refine ⟨{ toFun := fun c => ⟨c.hom _ t, ?_⟩, invFun := fun p => { hom := fun A _ _ => { toFun := fun x => G.map (ev x) p.val, map_mul' := build _ p.property A, map_one' := ?_ }, nat := ?_ }, left_inv := ?_, right_inv := ?_ }⟩
  · simp only [t, c.nat, evgen, map_mul]
  · apply mul_eq_left.mp
    simpa only [one_mul] using (build _ p.property A 1 1).symm
  · intro A B _ _ _ _ f x
    exact (G.comp (ev x) f p.val).trans (by rw [post]; rfl)
  · intro c; apply cext; funext A _ _; ext x
    change G.map (ev x) (c.hom _ t) = c.hom _ x
    rw [c.nat, evgen]
  · intro p; apply Subtype.ext
    change G.map (ev t) p.val = p.val
    have ht : ev t = AlgHom.id F (L F) := lex (congrArg Units.val (evgen t))
    rw [ht, G.ident]

