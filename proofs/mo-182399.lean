import OMAStatements.S_mo_182399

open OMA.S_mo_182399

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial

namespace OMA.P_mo_182399

noncomputable def piHomotopy {I : Type} {X Y : I → SSet.{0}} (f : ∀ i, X i ⟶ Y i)
    (g : ∀ i, Y i ⟶ X i) (H : ∀ i, SSet.Homotopy (f i ≫ g i) (𝟙 (X i))) :
    SSet.Homotopy (Limits.Pi.map f ≫ Limits.Pi.map g) (𝟙 (∏ᶜ X)) where
  h := Pi.lift fun i => (Pi.π X i ▷ Δ[1]) ≫ (H i).h
  h₀ := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.lift_π, SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]
    simp [SSet.RelativeMorphism.botEquiv]
  h₁ := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.lift_π, SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]
    simp [SSet.RelativeMorphism.botEquiv]
  rel := by
    first
      | (ext m y; exfalso; exact y.1.2)
      | (ext m k y; exfalso; exact y.1.2)
      | (ext m y; exfalso; obtain ⟨⟨a, ha⟩, b⟩ := y; simp at ha)
      | (ext m k y; exfalso; obtain ⟨⟨a, ha⟩, b⟩ := y; simp at ha)

lemma kan_pi {I : Type} (Y : I → SSet.{0}) (hY : ∀ i, SSet.KanComplex (Y i)) :
    SSet.KanComplex (∏ᶜ Y) := by
  rw [SSet.KanComplex.iff]
  intro n k f hf
  obtain ⟨φ0, hφ0⟩ := hf.exists_desc
  have key : ∀ i, ∃ ψ : Δ[n + 1] ⟶ Y i, ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      SSet.stdSimplex.δ j ≫ ψ = SSet.horn.ι k j hj ≫ φ0 ≫ Pi.π Y i := by
    intro i
    have := hY i
    exact (SSet.horn.IsCompatible.of_hom (φ0 ≫ Pi.π Y i)).exists_lift_of_kanComplex
  choose ψ hψ using key
  refine ⟨Pi.lift ψ, fun j hj => ?_⟩
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Pi.lift_π, hψ i j hj, ← Category.assoc, hφ0 j hj]

end OMA.P_mo_182399

theorem OMA.solution : type_of% @OMA.S_mo_182399.main := by
  intro I X Y hY hXY
  refine ⟨OMA.P_mo_182399.kan_pi Y hY, ?_⟩
  choose f g h1 h2 using hXY
  exact ⟨Limits.Pi.map f, Limits.Pi.map g,
    ⟨OMA.P_mo_182399.piHomotopy f g fun i => (h1 i).some⟩,
    ⟨OMA.P_mo_182399.piHomotopy g f fun i => (h2 i).some⟩⟩
