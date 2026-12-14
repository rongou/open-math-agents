import OMAStatements.S_mo_311332
import Mathlib
open CategoryTheory Opposite OMA.S_mo_311332
namespace Construction
universe u
variable (P : Presentation.{u})
abbrev Term (i : SimplexCategoryᵒᵖ) := Σ g : P.G, i.unop ⟶ P.dim g
inductive Rel (i : SimplexCategoryᵒᵖ) : Term P i → Term P i → Prop where
 | basic (r : P.R) (k : i.unop ⟶ P.arity r) : Rel i ⟨_, k ≫ P.lmap r⟩ ⟨_, k ≫ P.rmap r⟩
def pre {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) : Quot (Rel P i) → Quot (Rel P j) := Quot.lift (fun t => Quot.mk _ ⟨t.1, f.unop ≫ t.2⟩) (by
 intro x y h
 cases h with
 | basic r k => simpa only [← Category.assoc] using Quot.sound (Rel.basic (P := P) (i := j) r (f.unop ≫ k)))
def X : SSet.{u} where
 obj i := Quot (Rel P i)
 map f := ↾(pre P f)
 map_id i := by ext q; induction q using Quot.ind with | _ t => simp [pre]
 map_comp f g := by ext q; induction q using Quot.ind with | _ t => simp [pre, Category.assoc]
def gen : Assignment P (X P) := fun g => Quot.mk _ ⟨g, 𝟙 _⟩
variable (Y : SSet.{u}) (b : Assignment P Y) (hb : Respects P Y b)
def evalT {i} (t : Term P i) : Y.obj i := Y.map t.2.op (b t.1)
def desc : X P ⟶ Y where
 app i := ↾(Quot.lift (evalT P Y b) (by
   intro x y h
   cases h with
   | basic r k => simpa [evalT, Functor.map_comp] using congrArg (fun z => Y.map k.op z) (hb r)))
 naturality i j f := by
   ext q
   induction q using Quot.ind with
   | _ t => change Y.map (f.unop ≫ t.2).op (b t.1) = Y.map f (Y.map t.2.op (b t.1)); simp
end Construction
open Construction
theorem OMA.solution : type_of% @OMA.S_mo_311332.main := by
 intro P
 refine ⟨X P, gen P, ?_, ?_⟩
 · intro r
   change Quot.mk (Rel P (op (P.arity r))) ⟨_, P.lmap r ≫ 𝟙 _⟩ = Quot.mk _ ⟨_, P.rmap r ≫ 𝟙 _⟩
   simpa using Quot.sound (Rel.basic (P := P) (i := op (P.arity r)) r (𝟙 _))
 · intro Y b hb
   refine ⟨desc P Y b hb, ?_, ?_⟩
   · intro g
     change Y.map (𝟙 _).op (b g) = b g
     simp
   · intro f hf
     ext i q
     induction q using Quot.ind with
     | _ t =>
       obtain ⟨g,k⟩ := t
       have h := ConcreteCategory.congr_hom (f.naturality k.op) (gen P g)
       change f.app i (Quot.mk _ ⟨g,k ≫ 𝟙 _⟩) = Y.map k.op (f.app _ (gen P g)) at h
       change f.app i (Quot.mk _ ⟨g,k⟩) = Y.map k.op (b g)
       simpa [hf] using h
