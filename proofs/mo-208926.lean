-- Upstream: statements/mo-208926.lean (declaration OMA.S_mo_208926.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_208926
import Mathlib

open CategoryTheory OMA.S_mo_208926

namespace SB208926

universe u v w i j k

variable {M : Type u} {D : Type v} {B : Type w} [Category.{i} M] [Category.{j} D]
  [Category.{k} B]

lemma mem_vert {q : D ⥤ B} {x : D} {a : Aut x} : a ∈ vertical q x ↔ q.map a.hom = 𝟙 _ := by
  constructor
  · intro h
    have h' : onAut q x a = 1 := h
    exact congrArg Iso.hom h'
  · intro h
    have h' : onAut q x a = 1 := Iso.ext h
    exact h'

lemma cmp_inj (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] (x : M) :
    Function.Injective (comparison F q x) := by
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  apply F.map_injective
  exact congrArg (fun c : vertical q (F.obj x) => c.val.hom) h

lemma ident_of_bij (F : M ⥤ D) (q : D ⥤ B) (hb : ∀ x, Function.Bijective (comparison F q x))
    (hback : ∀ (x y : M) (f : x ⟶ y) (a : vertical (F ⋙ q) x) (b : vertical (F ⋙ q) y),
      F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom → a.val.hom ≫ f = f ≫ b.val.hom) :
    Identifies F q := by
  refine ⟨fun x => MulEquiv.ofBijective (comparison F q x) (hb x), fun x a => rfl, ?_⟩
  intro x y f a b
  constructor
  · intro h
    show F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
    rw [← F.map_comp, h, F.map_comp]
  · exact hback x y f a b

lemma bij_of_ident (F : M ⥤ D) (q : D ⥤ B) (h : Identifies F q) (x : M) :
    Function.Bijective (comparison F q x) := by
  obtain ⟨e, he, -⟩ := h
  have : ⇑(comparison F q x) = ⇑(e x) := funext fun a => (he x a).symm
  rw [this]
  exact (e x).bijective

lemma part1 (F : M ⥤ D) (q : D ⥤ B) (hT : HasTransport (F ⋙ q))
    (hc : ∀ (x y : M) (f : x ⟶ y) (a b : vertical q (F.obj x)),
        a.val.hom ≫ F.map f = b.val.hom ≫ F.map f → a = b) :
    Identifies F q ↔ ∀ x, Function.Bijective (comparison F q x) := by
  refine ⟨fun h x => bij_of_ident F q h x, fun hb => ident_of_bij F q hb ?_⟩
  intro x y f a b hab
  obtain ⟨a', ha'⟩ := hT x y f b
  have h1 : comparison F q x a' = comparison F q x a := by
    apply hc x y f
    show F.map a'.val.hom ≫ F.map f = F.map a.val.hom ≫ F.map f
    rw [← F.map_comp, ha', F.map_comp, hab]
  rw [← (hb x).1 h1]
  exact ha'

lemma part2 (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] :
    Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x) := by
  refine ⟨fun h x => (bij_of_ident F q h x).2,
    fun h => ident_of_bij F q (fun x => ⟨cmp_inj F q x, h x⟩) ?_⟩
  intro x y f a b hab
  apply F.map_injective
  rw [F.map_comp, F.map_comp]
  exact hab

lemma part3 (F : M ⥤ D) (q : D ⥤ B) [F.Full] [F.Faithful] : Identifies F q := by
  rw [part2]
  intro x b
  refine ⟨⟨F.preimageIso b.val, mem_vert.mpr ?_⟩, ?_⟩
  · show q.map (F.map (F.preimage b.val.hom)) = 𝟙 _
    rw [F.map_preimage]
    exact mem_vert.mp b.property
  · apply Subtype.ext
    apply Iso.ext
    show F.map (F.preimage b.val.hom) = b.val.hom
    exact F.map_preimage _

lemma part4 (T : D) (x : Under T) (q : D ⥤ B) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨c, rfl⟩
    exact Under.w c.val.hom
  · intro h
    refine ⟨⟨Under.isoMk a.val h, mem_vert.mpr ?_⟩, ?_⟩
    · exact mem_vert.mp a.property
    · apply Subtype.ext
      apply Iso.ext
      rfl

def swapB : (Bool : Type) ≅ Bool where
  hom := TypeCat.ofHom fun b => !b
  inv := TypeCat.ofHom fun b => !b
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun b => by cases b <;> rfl
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun b => by cases b <;> rfl

lemma part5 : ∃ x : Under (PUnit : Type), x.right = Bool ∧
      ¬ Function.Surjective (comparison (Under.forget (PUnit : Type))
        ((Functor.const (Type 0)).obj (PUnit : Type)) x) := by
  refine ⟨Under.mk (TypeCat.ofHom fun _ => true : (PUnit : Type) ⟶ Bool), rfl, fun hs => ?_⟩
  have hb : swapB ∈ vertical ((Functor.const (Type 0)).obj (PUnit : Type)) (Bool : Type) :=
    mem_vert.mpr rfl
  have h := (part4 (PUnit : Type) (Under.mk (TypeCat.ofHom fun _ => true : (PUnit : Type) ⟶ Bool))
    ((Functor.const (Type 0)).obj (PUnit : Type)) ⟨swapB, hb⟩).mp (hs ⟨swapB, hb⟩)
  have h' := congrArg (fun g : (PUnit : Type) ⟶ Bool => g PUnit.unit) h
  exact Bool.false_ne_true h'

end SB208926

open SB208926

theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  intro M D B _ _ _
  exact ⟨fun F q hT hc => part1 F q hT hc, fun F q _ => part2 F q, fun F q _ _ => part3 F q,
    fun T x q a => part4 T x q a, part5⟩
