import Mathlib

/-! # Is Rep(G, SL₂) representable by an algebraic space?
Source: https://mathoverflow.net/questions/436583

We use the representation groupoid (with conjugations as arrows). An algebraic
space, viewed as a stack, has discrete fibers, in particular at the rigid
base point with coefficient field ℚₚ. The theorem rules out even a faithful
functor from that fiber to a discrete category.
-/
namespace OMA.S_mo_436583
open CategoryTheory
noncomputable section
abbrev SL₂ (p : ℕ) [Fact p.Prime] := Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]
structure Rep (p : ℕ) [Fact p.Prime] (G : Type) [Group G] where
  ρ : G →* SL₂ p
instance (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Category (Rep p G) where
  Hom X Y := { a : SL₂ p // ∀ g, a * X.ρ g = Y.ρ g * a }
  id X := ⟨1, by simp⟩
  comp f g := ⟨g.val * f.val, fun t => by
    rw [mul_assoc, f.property t, ← mul_assoc, g.property t, mul_assoc]⟩
  id_comp := by intros; apply Subtype.ext; simp
  comp_id := by intros; apply Subtype.ext; simp
  assoc := by intros; apply Subtype.ext; simp [mul_assoc]
theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
    ¬ ∃ (S : Type) (F : Rep p G ⥤ Discrete S), F.Faithful := by sorry
end
end OMA.S_mo_436583
