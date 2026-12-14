import Mathlib
/-! # Finding a cover of the Hilbert functor corresponding to a cover of the Grassmannian
https://mathoverflow.net/questions/335946

We use the two data given in the question: the standard open chart cover and the natural Grassmann–Hilbert identification. The transport construction works for arbitrary scheme functors with these data. -/
namespace OMA.S_mo_335946
open AlgebraicGeometry CategoryTheory Opposite
universe u
abbrev PSh := Scheme.{u}ᵒᵖ ⥤ Type u
structure Chart (F : PSh.{u}) where
  mem : ∀ S : Scheme, F.obj (op S) → Prop
  restrict : ∀ {S T} (f : T ⟶ S) {x}, mem S x → mem T (F.map f.op x)

def Chart.functor {F : PSh} (A : Chart F) : PSh where
  obj S := {x : F.obj S // A.mem S.unop x}
  map f := TypeCat.ofHom fun x => ⟨F.map f x.1, A.restrict f.unop x.2⟩
  map_id S := by ext x; change F.map (𝟙 S) x.val = x.val; simp
  map_comp f g := by ext x; change F.map (f ≫ g) x.val = F.map g (F.map f x.val); simp

/-- The base change along every family is the subfunctor represented by an open of its base. -/
def OpenCover {F : PSh} {ι : Type} (A : ι → Chart F) : Prop :=
  ∀ (S : Scheme) (x : F.obj (op S)), ∃ U : ι → S.Opens,
    (∀ s : S, ∃ i, s ∈ U i) ∧ ∀ i (T : Scheme) (f : T ⟶ S),
      (A i).mem T (F.map f.op x) ↔ ∀ t : T, f t ∈ U i

/-- For the stated isomorphism e, take exactly the Hilbert families whose inverse image satisfies the coordinate-complement condition. -/
theorem main : ∀ (n k : ℕ) (G H : PSh.{u}) (e : G ≅ H)
    (A : {I : Finset (Fin (n+1)) // I.card = n-k} → Chart G), OpenCover A →
    ∃ B : {I : Finset (Fin (n+1)) // I.card = n-k} → Chart H,
      OpenCover B ∧ (∀ i S z, (B i).mem S z ↔ (A i).mem S (e.inv.app (op S) z)) ∧
      ∀ i, ∃ a : (A i).functor ≅ (B i).functor, ∀ S x, (a.hom.app S x).val = e.hom.app S x.val := by sorry
end OMA.S_mo_335946
