import Mathlib

/-!
# A groupoid for noncommutative generating functions

Benjamin Steinberg asks for words whose order survives on isomorphism classes,
a functor forgetting order, and a categorification of series by endofunctors.
Each word has independent permutations of the occurrences of each letter.
For a finite alphabet the target of the forgetful functor is the skeleton of
finite sets over the alphabet, indexed by their fibre cardinalities.

An endofunctor has coefficient given by the output length divided by the size
of the input automorphism group. Addition and ordered Cauchy multiplication
lift to bifunctors on the full endofunctor category when the alphabet is
nonempty. All series with natural coefficients are realized. A two-letter
example witnesses noncommutativity. One letter recovers finite sets and
bijections with the usual factorial denominators. For the empty alphabet
the only output word has length zero.

Qiaochu Yuan suggested forgetting word order and using coefficient-valued
species in the original discussion. This construction retains nontrivial
symmetries in the word groupoid and realizes scalar series by monochromatic
outputs in its own endofunctor category.

https://mathoverflow.net/questions/82868
-/
open CategoryTheory
noncomputable section
namespace OMA.S_mo_82868
universe u

/-- A skeleton of the groupoid of finite sets over X, specified by fibre sizes. -/
structure Family (X : Type u) where
  size : X → ℕ

instance (X : Type u) : Groupoid (Family X) where
  Hom a b := ∀ x, Fin (a.size x) ≃ Fin (b.size x)
  id a x := Equiv.refl _
  comp f g x := (f x).trans (g x)
  inv f x := (f x).symm
  id_comp f := by funext x; exact Equiv.refl_trans _
  comp_id f := by funext x; exact Equiv.trans_refl _
  assoc _ _ _ := rfl
  inv_comp f := by funext x; exact Equiv.symm_trans_self _
  comp_inv f := by funext x; exact Equiv.self_trans_symm _

/-- Objects remember the order of letters. Morphisms also permute each colour fibre. -/
structure Word (X : Type u) where
  letters : List X
  deriving DecidableEq

def eraseOrder {X : Type u} [DecidableEq X] (w : Word X) : Family X :=
  ⟨fun x => w.letters.count x⟩

instance (X : Type u) [DecidableEq X] : Groupoid (Word X) where
  Hom a b := PLift (a.letters=b.letters) × (eraseOrder a ⟶ eraseOrder b)
  id _ := ⟨⟨rfl⟩,𝟙 _⟩
  comp f g := ⟨⟨f.1.down.trans g.1.down⟩,f.2 ≫ g.2⟩
  inv f := ⟨⟨f.1.down.symm⟩,Groupoid.inv f.2⟩
  id_comp _ := Prod.ext (Subsingleton.elim ..) (Category.id_comp _)
  comp_id _ := Prod.ext (Subsingleton.elim ..) (Category.comp_id _)
  assoc _ _ _ := Prod.ext (Subsingleton.elim ..) (Category.assoc ..)
  inv_comp _ := Prod.ext (Subsingleton.elim ..) (Groupoid.inv_comp _)
  comp_inv _ := Prod.ext (Subsingleton.elim ..) (Groupoid.comp_inv _)

def forget {X : Type u} [DecidableEq X] : Word X ⥤ Family X where
  obj := eraseOrder
  map f := f.2

/-- Concatenation keeps the object-level order of the two factors. -/
def join {X : Type u} (a b : Word X) : Word X := ⟨a.letters++b.letters⟩

/-- Finite cardinals and all bijections, a skeleton of finite sets and bijections. -/
structure Size where
  n : ℕ
  deriving DecidableEq

instance : Groupoid Size where
  Hom a b := Fin a.n ≃ Fin b.n
  id _ := Equiv.refl _
  comp := Equiv.trans
  inv := Equiv.symm
  id_comp _ := Equiv.refl_trans _
  comp_id _ := Equiv.trans_refl _
  assoc _ _ _ := rfl
  inv_comp _ := Equiv.symm_trans_self _
  comp_inv _ := Equiv.self_trans_symm _

abbrev Sym {X : Type u} [DecidableEq X] (w : Word X) := ∀ x : X, Equiv.Perm (Fin (w.letters.count x))

def leftWord {X : Type u} (w : Word X) (k : Fin (w.letters.length+1)) : Word X := ⟨w.letters.take k⟩
def rightWord {X : Type u} (w : Word X) (k : Fin (w.letters.length+1)) : Word X := ⟨w.letters.drop k⟩

abbrev Endofunctors (X : Type u) [DecidableEq X] := Word X ⥤ Word X

def endCoeff {X : Type u} [DecidableEq X] (F : Word X ⥤ Word X) (w : Word X) : ℚ :=
  ((F.obj w).letters.length:ℚ) / (Nat.card (Sym w):ℚ)

theorem main :
    (∀ (X : Type u) [Fintype X] [DecidableEq X],
      (∃ M : MonoidalCategory (Word X), ∀ a b : Word X, M.tensorObj a b = join a b) ∧
      (∀ a b : Word X, Nonempty (a ≅ b) ↔ a.letters=b.letters) ∧
      (∀ a b : Word X, Nonempty (forget.obj a ≅ forget.obj b) ↔ a.letters.Perm b.letters) ∧
      (∀ d : Family X, ∃ w : Word X, Nonempty (forget.obj w ≅ d)) ∧
      (∀ w : Word X, Nat.card (w ⟶ w) = ∏ x : X, (w.letters.count x).factorial) ∧
      (∀ x : X, ∃ J : Size ⥤ Word X, Nonempty J.FullyFaithful ∧
        ∀ n : Size, (J.obj n).letters=List.replicate n.n x) ∧
      (∀ x : X, ∃ plus product : (Endofunctors X × Endofunctors X) ⥤ Endofunctors X,
        (∀ (F G : Endofunctors X) (w : Word X),
          endCoeff (plus.obj (F,G)) w = endCoeff F w + endCoeff G w ∧
          endCoeff (product.obj (F,G)) w = ∑ k : Fin (w.letters.length+1),
            endCoeff F (leftWord w k) * endCoeff G (rightWord w k)) ∧
        ∀ a : List X → ℕ, ∃ F : Endofunctors X, ∀ w : Word X, endCoeff F w = a w.letters)) ∧
    Nonempty (Size ≌ Word Unit) ∧
    (∀ (F : Endofunctors Unit) (w : Word Unit),
      endCoeff F w = ((F.obj w).letters.length:ℚ)/(w.letters.length.factorial:ℚ)) ∧
    (∀ (F : Endofunctors Empty) (w : Word Empty), endCoeff F w = 0) ∧
    (∃ product : (Endofunctors Bool × Endofunctors Bool) ⥤ Endofunctors Bool,
      (∀ (F G : Endofunctors Bool) (w : Word Bool), endCoeff (product.obj (F,G)) w =
        ∑ k : Fin (w.letters.length+1), endCoeff F (leftWord w k) * endCoeff G (rightWord w k)) ∧
      ∃ (F G : Endofunctors Bool) (w : Word Bool),
        endCoeff (product.obj (F,G)) w = 1 ∧ endCoeff (product.obj (G,F)) w = 0) := by
  sorry

end OMA.S_mo_82868
