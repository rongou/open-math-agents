import Mathlib

namespace OMA.S_mo_484489

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Simplicial HomotopicalAlgebra

universe u

/-- A simplicial set with a marking in each positive dimension. -/
structure Strat where
  X : SSet.{u}
  thin (d : ℕ) : Set (X _⦋d⦌)
  noVertices : thin 0 = ∅
  degenerate (d : ℕ) : X.degenerate d ⊆ thin d

namespace Strat

instance : Category Strat.{u} where
  Hom A B := { f : A.X ⟶ B.X // ∀ d, Set.MapsTo (f.app (Opposite.op ⦋d⦌)) (A.thin d) (B.thin d) }
  id A := ⟨𝟙 A.X, fun _ _ h => h⟩
  comp f g := ⟨f.val ≫ g.val, fun d _ h => g.property d (f.property d h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- The terminal simplicial set, with all positive dimensional simplices thin. -/
def point : Strat.{u} where
  X := 𝟙_ SSet.{u}
  thin d := { _x | 0 < d }
  noVertices := by simp
  degenerate d := by
    rintro x ⟨m, hm, _⟩
    exact lt_of_le_of_lt (Nat.zero_le m) hm

def pointIsTerminal : IsTerminal point.{u} :=
  IsTerminal.ofUniqueHom (fun A => ⟨toUnit A.X, by
    intro d x hx
    cases d with
    | zero =>
      rw [A.noVertices] at hx
      exact hx.elim
    | succ => exact Nat.succ_pos _⟩)
    (fun _ f => Subtype.ext (toUnit_unique f.val _))

/-- A simplex in the cartesian product is thin exactly when both components are thin. -/
def product (A B : Strat.{u}) : Strat.{u} where
  X := A.X ⊗ B.X
  thin d := { x | x.1 ∈ A.thin d ∧ x.2 ∈ B.thin d }
  noVertices := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h : x.1 ∈ A.thin 0 := hx.1
    rw [A.noVertices] at h
    exact h
  degenerate d := fun _ hx =>
    ⟨A.degenerate d (SSet.degenerate_app_apply hx (fst A.X B.X)),
     B.degenerate d (SSet.degenerate_app_apply hx (snd A.X B.X))⟩

def productFan (A B : Strat.{u}) : BinaryFan A B :=
  BinaryFan.mk (P := product A B)
    ⟨fst A.X B.X, fun _ _ h => h.1⟩ ⟨snd A.X B.X, fun _ _ h => h.2⟩

def productIsLimit (A B : Strat.{u}) : IsLimit (productFan A B) :=
  BinaryFan.IsLimit.mk _
    (fun f g => ⟨lift f.val g.val, fun d _ h => ⟨f.property d h, g.property d h⟩⟩)
    (fun f g => Subtype.ext (lift_fst f.val g.val))
    (fun f g => Subtype.ext (lift_snd f.val g.val))
    (fun f g m hf hg => Subtype.ext (CartesianMonoidalCategory.hom_ext m.val
      (lift f.val g.val) ((congrArg Subtype.val hf).trans (lift_fst _ _).symm)
      ((congrArg Subtype.val hg).trans (lift_snd _ _).symm)))

instance : CartesianMonoidalCategory Strat.{u} :=
  .ofChosenFiniteProducts ⟨_, pointIsTerminal⟩
    (fun A B => ⟨productFan A B, productIsLimit A B⟩)

instance : BraidedCategory Strat.{u} := .ofCartesianMonoidalCategory

/-- Restrict the marking to a simplicial subset. -/
def restrict (A : Strat.{u}) (S : A.X.Subcomplex) : Strat.{u} where
  X := S
  thin d := (S.ι.app _) ⁻¹' A.thin d
  noVertices := by simp [A.noVertices]
  degenerate d := fun _ h => A.degenerate d (SSet.degenerate_app_apply h S.ι)

def inclusion (A : Strat.{u}) (S : A.X.Subcomplex) : A.restrict S ⟶ A :=
  ⟨S.ι, fun _ _ h => h⟩

/-- Mark the degeneracies and the positive dimensional simplices satisfying P. -/
def mark (X : SSet.{u}) (P : ∀ d, X _⦋d⦌ → Prop) : Strat.{u} where
  X := X
  thin d := X.degenerate d ∪ { a | 0 < d ∧ P d a }
  noVertices := by simp
  degenerate _ := Set.subset_union_left

/-- The image of the simplex contains k and all its immediate neighbors in [n]. -/
def admissible {n d : ℕ} (k : Fin (n + 1)) (a : (Δ[n] : SSet.{u}) _⦋d⦌) : Prop :=
  ∀ j : Fin (n + 1), Nat.dist j.val k.val ≤ 1 → j ∈ Set.range a

def simplex (n : ℕ) (k : Fin (n + 1)) : Strat.{u} :=
  mark Δ[n] fun _ a => admissible k a

/-- The regular inclusion of the k-complicial horn. -/
def hornExtension (n : ℕ) (k : Fin (n + 1)) :=
  (simplex.{u} n k).inclusion (SSet.horn n k)

/-- The primed simplex also marks all codimension one faces belonging to the horn. -/
def prime (n : ℕ) (k : Fin (n + 1)) : Strat.{u} :=
  mark Δ[n] fun d a => admissible k a ∨ (d + 1 = n ∧ a ∈ (SSet.horn n k).obj _)

/-- The doubly primed simplex marks every codimension one face. -/
def doublePrime (n : ℕ) (k : Fin (n + 1)) : Strat.{u} :=
  mark Δ[n] fun d a => admissible k a ∨ d + 1 = n

def thinnessExtension (n : ℕ) (k : Fin (n + 1)) :
    prime.{u} n k ⟶ doublePrime.{u} n k :=
  ⟨𝟙 _, fun _ _ h => h.imp_right fun h' => ⟨h'.1, h'.2.imp_right And.left⟩⟩

def extendsAlong (Z : Strat.{u}) {A B : Strat.{u}} (i : A ⟶ B) : Prop :=
  ∀ f : A ⟶ Z, ∃ g : B ⟶ Z, i ≫ g = f

/-- Extension against both families of elementary anodyne maps, including outer horns. -/
def WeakComplicial (Z : Strat.{u}) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ k : Fin (n + 1), Z.extendsAlong (hornExtension n k)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ k : Fin (n + 1), Z.extendsAlong (thinnessExtension n k))

end Strat

/-- The defining cofibrations and fibrant objects of the complicial model structure. -/
def IsVerity (V : ModelCategory Strat.{u}) : Prop :=
  letI := V
  cofibrations Strat.{u} = MorphismProperty.monomorphisms Strat.{u} ∧
    ∀ Z : Strat.{u}, IsFibrant Z ↔ Z.WeakComplicial

/-- Hadrian Heine, https://mathoverflow.net/questions/484489

Does a model structure exist on stratified simplicial commutative monoids in
which forgetting the monoid structure detects and preserves both fibrations
and weak equivalences?

> Let Strat be the category of stratified simplicial sets, which are simplicial sets
> equipped with a choice of simplices containing all degenerate simplices, and
> simplicial maps preserving the choices of simplices.

The chosen simplices are called thin. Only positive dimensional simplices can be
thin, following Definition 5 of Verity’s cited paper. The sets of simplices lie
in an arbitrary fixed universe.

> Verity constructed a model structure on Strat whose cofibrations are precisely
> the monomorphisms and whose fibrant objects are a model for weak ω-categories.

This given model structure V is an explicit hypothesis. IsVerity identifies it
by its cofibrations and fibrant objects, which determine a model structure
(Joyal, §50.10, https://www.math.uchicago.edu/~may/IMA/JOYAL/JoyalDec08.pdf#page=219).
The fibrant objects are the weak complicial sets of Verity’s original model.
They admit extensions along all complicial horns for n ≥ 1 and all thinness
extensions for n ≥ 2, including both outer indices. There is no saturation or
truncation requirement (https://arxiv.org/pdf/math/0604414, Notation 9,
Definition 14, Example 91 and §6.3).

> Is there a right transferred model structure on the category Cmon(Strat)
> of commutative monoid objects in Strat?

CommMon uses the cartesian product in Strat, with a pair thin exactly when
both entries are thin. The monoids are unital. Right transfer means that the
weak equivalences and fibrations are respectively the inverse images of those
of V under the forgetful functor. Both structures use Mathlib’s ModelCategory.

Not stated here: the question about symmetric pushout powers, a separate sufficient criterion.

For 1 ≤ n ≤ 5, 0 ≤ k ≤ n and 0 ≤ d ≤ n + 1, I enumerated the monotone maps
[d] → [n]. The horn and marking formulas agreed with the omitted-vertex and
adjacent-face descriptions in all 13,215 cases. Each of the 18 thinness
extensions added exactly the face opposite k. In degree one of the nerves of
cyclic groups of orders 2, 3 and 4, testing all markings containing the identity
gave respectively 2, 2 and 3 markings preserved by addition, exactly the subgroups.
-/
theorem main :
    ∀ V : ModelCategory Strat.{u}, IsVerity V →
    ∃ M : ModelCategory (CommMon Strat.{u}),
      letI := V
      letI := M
      weakEquivalences (CommMon Strat.{u}) =
        (weakEquivalences Strat.{u}).inverseImage (CommMon.forget Strat.{u}) ∧
      fibrations (CommMon Strat.{u}) =
        (fibrations Strat.{u}).inverseImage (CommMon.forget Strat.{u}) := by
  sorry

end OMA.S_mo_484489
