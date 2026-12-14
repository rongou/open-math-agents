import OMAStatements.S_mo_325569

open CategoryTheory Bicategory
open OMA.S_mo_325569

universe u

namespace OMA.P_mo_325569

variable {C : Type u} [Bicategory.{u,u} C]

/-- Whiskering an equality of whiskered 2-cells further keeps it an equality. -/
lemma whisker_eq_comp {a b c d : C} {f g : a ⟶ b} (α β : f ⟶ g) (q : b ⟶ c) (r : c ⟶ d)
    (h : α ▷ q = β ▷ q) : α ▷ (q ≫ r) = β ▷ (q ≫ r) := by
  rw [whiskerRight_comp, whiskerRight_comp, h]

/-- If a twice whiskered 2-cell is invertible, so is the cell whiskered by the composite. -/
lemma whisker_iso_comp {a b c d : C} {f g : a ⟶ b} (α : f ⟶ g) (q : b ⟶ c) (r : c ⟶ d)
    (h : IsIso ((α ▷ q) ▷ r)) : IsIso (α ▷ (q ≫ r)) := by
  rw [whiskerRight_comp]
  infer_instance

/-- In a 2-filtered bicategory every 2-cell becomes invertible after whiskering. -/
lemma exists_whisker_isIso (hC : TwoFiltered C) {a b : C} {f g : a ⟶ b} (α : f ⟶ g) :
    ∃ (z : C) (q : b ⟶ z), IsIso (α ▷ q) := by
  obtain ⟨_, _, h2, h3⟩ := hC
  obtain ⟨z₁, q₁, ⟨e⟩⟩ := h2 a b f g
  obtain ⟨z₂, r, hr⟩ := h3 a z₁ (f ≫ q₁) (f ≫ q₁) (α ▷ q₁ ≫ e.inv) (𝟙 _)
  rw [comp_whiskerRight, id_whiskerRight] at hr
  have hx : (α ▷ q₁) ▷ r = inv (e.inv ▷ r) := by
    rw [← Category.comp_id ((α ▷ q₁) ▷ r), ← IsIso.hom_inv_id (e.inv ▷ r), ← Category.assoc,
      hr, Category.id_comp]
  have hiso : IsIso ((α ▷ q₁) ▷ r) := by
    rw [hx]
    infer_instance
  exact ⟨z₂, q₁ ≫ r, whisker_iso_comp α q₁ r hiso⟩

/-- In a 2-filtered bicategory any two parallel 2-cells are equalized by a whiskering that
makes them invertible. -/
lemma exists_whisker_eq_isIso (hC : TwoFiltered C) {a b : C} {f g : a ⟶ b} (α β : f ⟶ g) :
    ∃ (z : C) (q : b ⟶ z), α ▷ q = β ▷ q ∧ IsIso (α ▷ q) := by
  obtain ⟨z₁, q₁, h₁⟩ := hC.2.2.2 a b f g α β
  obtain ⟨z₂, r, hr⟩ := exists_whisker_isIso hC (α ▷ q₁)
  refine ⟨z₂, q₁ ≫ r, whisker_eq_comp α β q₁ r h₁, whisker_iso_comp α q₁ r hr⟩

theorem forward (hC : TwoFiltered C) (s : Shape) : Function.Surjective (restrict C s) := by
  cases s with
  | empty =>
    intro d
    obtain ⟨c⟩ := hC.1
    exact ⟨⟨d, c⟩, rfl⟩
  | objects =>
    intro d
    obtain ⟨a, b⟩ := d
    obtain ⟨z, ⟨pq⟩⟩ := hC.2.1 a b
    exact ⟨⟨(a, b), ⟨z, pq⟩⟩, rfl⟩
  | arrows =>
    intro d
    obtain ⟨a, b, f, g⟩ := d
    obtain ⟨z, q, ⟨e⟩⟩ := hC.2.2.1 a b f g
    exact ⟨⟨⟨a, b, f, g⟩, ⟨z, g ≫ q, q, e, Iso.refl _⟩⟩, rfl⟩
  | cells =>
    intro d
    obtain ⟨a, b, f, g, α, β⟩ := d
    obtain ⟨z, q, hq, hi⟩ := exists_whisker_eq_isIso hC α β
    refine ⟨⟨⟨a, b, f, g, α, β⟩, ⟨z, g ≫ q, q, asIso (α ▷ q), Iso.refl _, PLift.up ⟨?_, ?_⟩⟩⟩, rfl⟩
    · simp
    · simp [hq]

theorem backward (h : ∀ s : Shape, Function.Surjective (restrict C s)) : TwoFiltered C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨_, c⟩, _⟩ := h Shape.empty PUnit.unit
    exact ⟨c⟩
  · intro a b
    obtain ⟨⟨d, c⟩, hx⟩ := h Shape.objects (a, b)
    change d = (a, b) at hx
    subst hx
    obtain ⟨z, p, q⟩ := c
    exact ⟨z, ⟨(p, q)⟩⟩
  · intro a b f g
    obtain ⟨⟨d, c⟩, hx⟩ := h Shape.arrows ⟨a, b, f, g⟩
    change d = ⟨a, b, f, g⟩ at hx
    subst hx
    obtain ⟨z, p, q, i, j⟩ := c
    exact ⟨z, q, ⟨i ≪≫ j.symm⟩⟩
  · intro a b f g α β
    obtain ⟨⟨d, c⟩, hx⟩ := h Shape.cells ⟨a, b, f, g, α, β⟩
    change d = ⟨a, b, f, g, α, β⟩ at hx
    subst hx
    obtain ⟨z, p, q, i, j, ⟨h1, h2⟩⟩ := c
    refine ⟨z, q, ?_⟩
    rw [← cancel_mono j.hom, h1, h2]

end OMA.P_mo_325569

theorem OMA.solution : type_of% @OMA.S_mo_325569.main := by
  intro C _ _
  exact ⟨OMA.P_mo_325569.forward, OMA.P_mo_325569.backward⟩
