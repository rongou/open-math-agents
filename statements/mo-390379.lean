import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Endomorphism

/-!
# Automorphism of a stack morphism (MO 390379)

Let `p : 𝒳 ⥤ 𝒮` be a category fibered in groupoids over `𝒮`, and let `s : p.Fiber S`
represent a morphism `S → X` via the 2-Yoneda lemma.
1. The automorphism group `Aut(S/X)` is identified with pairs `(φ, ψ) : Aut S × Aut s.1`
   such that `ψ` lifts `φ` (`p.IsHomLift φ.hom ψ.hom`), which is isomorphic to `Aut s.1`.
   The projection `(φ, ψ) ↦ φ` is a group homomorphism to `Aut S` whose kernel is
   `Aut_{Fiber p S} s` (automorphisms of `s` over `S`).
   For any fixed `φ : Aut S`, every morphism `s ⟶ s` lifting `φ.hom` is an isomorphism,
   and `Aut_{Fiber p S} s` acts freely and transitively on the set of lifts over `φ`.
2. Given another object `t : p.Fiber T` (representing `g : T → X`), `Aut(S/X)` acts on
   the `U`-points of the 2-fiber product `S ×_{X,g} T`, preserving the projection to `T`,
   transforming the projection to `S` by `φ`, and descending to isomorphism classes.
-/

namespace OMA.S_mo_390379

open CategoryTheory

universe v₁ u₁ v₂ u₂

section

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- Pairs `(φ, ψ)` of an automorphism `φ : Aut S` and `ψ : Aut s.1` with `ψ` lifting `φ`. -/
abbrev StackAut (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : Type (max v₁ v₂) :=
  { pair : Aut S × Aut s.1 // p.IsHomLift pair.1.hom pair.2.hom }

/-- Group structure on `StackAut p S s` inherited from `Aut S` and `Aut s.1`. -/
instance stackAutGroup (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : Group (StackAut p S s) where
  one := ⟨(1, 1), IsHomLift.id s.2⟩
  mul g h := ⟨(g.1.1 * h.1.1, g.1.2 * h.1.2), by
    have := g.2
    have := h.2
    show p.IsHomLift (h.1.1.hom ≫ g.1.1.hom) (h.1.2.hom ≫ g.1.2.hom)
    infer_instance⟩
  inv g := ⟨(g.1.1⁻¹, g.1.2⁻¹), @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _ g.1.1 g.1.2 g.2⟩
  mul_assoc a b c := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
  one_mul a := Subtype.ext (Prod.ext (one_mul _) (one_mul _))
  mul_one a := Subtype.ext (Prod.ext (mul_one _) (mul_one _))
  inv_mul_cancel a := Subtype.ext (Prod.ext (inv_mul_cancel _) (inv_mul_cancel _))

/-- Vertical automorphisms of `s` in the fiber `p.Fiber S` (e.g. `Aut_S(C)`). -/
abbrev VerticalAut (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : Type v₂ :=
  Aut s

/-- Morphisms `s ⟶ s` in `𝒳` lying over a fixed `φ : Aut S`. -/
abbrev LiftOver (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) (φ : Aut S) : Type v₂ :=
  { ψ : s.1 ⟶ s.1 // p.IsHomLift φ.hom ψ }

/-- A `U`-point of the 2-fiber product `S ×_{X, g} T`, consisting of `x : p.Fiber U`
together with morphisms `x ⟶ s` and `x ⟶ t` in `𝒳`. -/
abbrev FiberProdPt (p : 𝒳 ⥤ 𝒮) {S T : 𝒮} (s : p.Fiber S) (t : p.Fiber T) (U : 𝒮) :
    Type (max u₂ v₂) :=
  Σ (x : p.Fiber U), (x.1 ⟶ s.1) × (x.1 ⟶ t.1)

/-- Isomorphism relation on `U`-points of `S ×_{X, g} T` via vertical isomorphisms in `p.Fiber U`. -/
def fiberProdRel (p : 𝒳 ⥤ 𝒮) {S T : 𝒮} (s : p.Fiber S) (t : p.Fiber T) (U : 𝒮)
    (pt₁ pt₂ : FiberProdPt p s t U) : Prop :=
  ∃ ι : pt₁.1 ≅ pt₂.1, ι.hom.1 ≫ pt₂.2.1 = pt₁.2.1 ∧ ι.hom.1 ≫ pt₂.2.2 = pt₁.2.2

/-- Setoid of isomorphism classes of `U`-points of `S ×_{X, g} T`. -/
def fiberProdSetoid (p : 𝒳 ⥤ 𝒮) {S T : 𝒮} (s : p.Fiber S) (t : p.Fiber T) (U : 𝒮) :
    Setoid (FiberProdPt p s t U) where
  r := fiberProdRel p s t U
  iseqv :=
    ⟨fun pt => ⟨Iso.refl pt.1, Category.id_comp _, Category.id_comp _⟩,
     fun {_ pt₂} ⟨ι, h₁, h₂⟩ => ⟨ι.symm, by
       rw [← h₁, ← Category.assoc]
       have hid : (ι.symm.hom.1 ≫ ι.hom.1) = 𝟙 pt₂.1.1 :=
         congrArg (fun f : pt₂.1 ⟶ pt₂.1 => f.1) ι.inv_hom_id
       rw [hid, Category.id_comp], by
       rw [← h₂, ← Category.assoc]
       have hid : (ι.symm.hom.1 ≫ ι.hom.1) = 𝟙 pt₂.1.1 :=
         congrArg (fun f : pt₂.1 ⟶ pt₂.1 => f.1) ι.inv_hom_id
       rw [hid, Category.id_comp]⟩,
     fun ⟨ι₁, h₁a, h₁b⟩ ⟨ι₂, h₂a, h₂b⟩ => ⟨ι₁.trans ι₂, by
       rw [← h₁a, ← h₂a, ← Category.assoc]; rfl, by
       rw [← h₁b, ← h₂b, ← Category.assoc]; rfl⟩⟩

end

/-- Main theorem for MO 390379:
1. For a category `p : 𝒳 ⥤ 𝒮` fibered in groupoids (every morphism in `𝒳` over an isomorphism
   in `𝒮` is an isomorphism), `StackAut p S s` is multiplicatively equivalent to `Aut s.1`,
   the base projection `StackAut p S s →* Aut S` has kernel multiplicatively equivalent to
   `VerticalAut p S s`, every lift `ψ : LiftOver p S s φ` is an isomorphism in `𝒳`, and
   `VerticalAut p S s` acts freely and transitively on `LiftOver p S s φ`.
2. For any `t : p.Fiber T` and `U : 𝒮`, `StackAut p S s` has a left `MulAction` on
   `FiberProdPt p s t U` (acting by `a ≫ g.1.2.hom` on the `S`-leg and fixing the `T`-leg)
   which preserves the `T`-projection, transforms the `S`-projection by `g.1.1.hom`,
   and descends to a left `MulAction` on `Quotient (fiberProdSetoid p s t U)`. -/
theorem main :
    ∀ {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
      (p : 𝒳 ⥤ 𝒮)
      (_hiso : ∀ {R S : 𝒮} {a b : 𝒳} (φ : R ≅ S) (ψ : a ⟶ b), p.IsHomLift φ.hom ψ → IsIso ψ)
      (S : 𝒮) (s : p.Fiber S),
    (Nonempty (StackAut p S s ≃* Aut s.1)) ∧
    (∃ projBase : StackAut p S s →* Aut S,
      (∀ g, projBase g = g.1.1) ∧
      (∃ incl : VerticalAut p S s →* StackAut p S s,
        Function.Injective incl ∧
        (∀ g, projBase g = 1 ↔ ∃ α, incl α = g))) ∧
    (∀ (φ : Aut S) (ψ : LiftOver p S s φ), IsIso ψ.1) ∧
    (∀ (φ : Aut S) (ψ₁ ψ₂ : LiftOver p S s φ),
      ∃! α : VerticalAut p S s, α.hom.1 ≫ ψ₁.1 = ψ₂.1) ∧
    (∀ (T : 𝒮) (t : p.Fiber T) (U : 𝒮),
      ∃ (_ : MulAction (StackAut p S s) (FiberProdPt p s t U)),
        (∀ (g : StackAut p S s) (pt : FiberProdPt p s t U),
          g • pt = ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩ ∧
          p.map (pt.2.1 ≫ g.1.2.hom) ≫ eqToHom s.2 = (p.map pt.2.1 ≫ eqToHom s.2) ≫ g.1.1.hom) ∧
        (∃ _ : MulAction (StackAut p S s) (Quotient (fiberProdSetoid p s t U)),
          ∀ (g : StackAut p S s) (pt : FiberProdPt p s t U),
            g • Quotient.mk (fiberProdSetoid p s t U) pt =
              Quotient.mk (fiberProdSetoid p s t U) (g • pt))) := by
  sorry

end OMA.S_mo_390379
