import Mathlib

/-!
# The boundary for a p-divisible group
https://mathoverflow.net/questions/337282

Work in any abelian category, in particular abelian fppf sheaves over Spec R.
There G is the sheaf of the p-divisible group, i includes its finite kernel,
and A is the additive group with its canonical scalar action. Multiplication
on G is an epimorphism locally, with no surjectivity requirement on R-points.
Hom means morphisms of sheaves, hence additive maps natural in the test scheme.
The vanishing concerns G itself, not its finite truncation or the tangent
space of the dual. Following Piotr Achinger's comment, take the pushout
in sheaves. This requires no quotient in the category of p-divisible groups.
We use the Yoneda product sign convention for the boundary.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe w v u r
namespace OMA.S_mo_337282

/-- The sheaf pushout identifies the two images of each kernel section.
The projection descends from multiplication on G and zero on A. -/
noncomputable abbrev extension {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex C) {A : C} (f : S.X₁ ⟶ A) : ShortComplex C :=
  ShortComplex.mk (pushout.inr S.f f)
    (pushout.desc (f := S.f) (g := f) S.g 0 (by simp)) (by exact pushout.inr_desc _ _ _)

theorem main :
    ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
      {R : Type r} [CommRing R] (p n : ℕ) (_ : (p : R) ^ n = 0)
      (K G A : C) (_ : R →+* End A) (i : K ⟶ G)
      (hz : i ≫ ((p ^ n) • 𝟙 G) = 0)
      (hs : (ShortComplex.mk i ((p ^ n) • 𝟙 G) hz).ShortExact),
      (∀ f : G ⟶ A, ((p ^ n) • 𝟙 G) ≫ f = 0 ∧ f = 0) ∧
      (∀ x : Abelian.Ext.{w} G A 1,
        (Ext.mk₀ ((p ^ n) • 𝟙 G)).comp x (zero_add 1) = 0) ∧
      ∃ δ : (K ⟶ A) ≃+ Abelian.Ext.{w} G A 1, ∀ f : K ⟶ A,
        δ f = hs.extClass.comp (Ext.mk₀ f) (add_zero 1) ∧
        ∃ ht : (extension (ShortComplex.mk i ((p ^ n) • 𝟙 G) hz) f).ShortExact,
          ht.extClass = δ f := by
  sorry

end OMA.S_mo_337282
