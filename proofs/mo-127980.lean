import OMAStatements.S_mo_127980
import Mathlib

namespace LabA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

/-- A split short exact sequence `A ⟶ Z ⟶ B` (retraction `r`, section `s`) gives a
distinguished triangle whose third map is zero. -/
lemma split_distinguished {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {A B Z : T} (k : A ⟶ Z) (p : Z ⟶ B) (r : Z ⟶ A) (s : B ⟶ Z)
    (hkr : k ≫ r = 𝟙 A) (hsp : s ≫ p = 𝟙 B) (hkp : k ≫ p = 0) (hsr : s ≫ r = 0)
    (tot : r ≫ k + p ≫ s = 𝟙 Z) :
    Triangle.mk k p (0 : B ⟶ (shiftFunctor T (1 : ℤ)).obj A)
      ∈ distinguishedTriangles (C := T) := by
  have h1 : biprod.lift r p ≫ biprod.desc k s = 𝟙 Z := by rw [biprod.lift_desc, tot]
  have h2 : biprod.desc k s ≫ biprod.lift r p = 𝟙 (A ⊞ B) := by
    ext <;> simp [hkr, hkp, hsp, hsr]
  have c1 : k ≫ biprod.lift r p = 𝟙 A ≫ biprod.inl := by
    ext <;> simp [hkr, hkp]
  have c2 : p ≫ 𝟙 B = biprod.lift r p ≫ biprod.snd := by simp
  have c3 : (0 : B ⟶ (shiftFunctor T (1 : ℤ)).obj A) ≫ (shiftFunctor T (1 : ℤ)).map (𝟙 A)
      = 𝟙 B ≫ (0 : B ⟶ (shiftFunctor T (1 : ℤ)).obj A) := by simp
  exact isomorphic_distinguished _ (binaryBiproductTriangle_distinguished A B) _
    (Triangle.isoMk _ _ (Iso.refl A)
      (⟨biprod.lift r p, biprod.desc k s, h1, h2⟩ : Z ≅ A ⊞ B) (Iso.refl B) c1 c2 c3)

/-- The octahedron on a composite `l ≫ p = h`, where `p` is a split epimorphism with
kernel `k`: the middle triangle is the rotation of the split triangle `(k, p, 0)`. -/
lemma core {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    [IsTriangulated T] {X Y Z D C : T} (l : X ⟶ Z) (p : Z ⟶ Y) (h : X ⟶ Y)
    (comm : l ≫ p = h) (k : Y ⟶ Z)
    (hk : Triangle.mk k p (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y)
      ∈ distinguishedTriangles (C := T))
    (a : Z ⟶ D) (b : D ⟶ (shiftFunctor T (1 : ℤ)).obj X)
    (hab : Triangle.mk l a b ∈ distinguishedTriangles (C := T))
    (v : Y ⟶ C) (w : C ⟶ (shiftFunctor T (1 : ℤ)).obj X)
    (hvw : Triangle.mk h v w ∈ distinguishedTriangles (C := T)) :
    ∃ (u : D ⟶ C) (z : C ⟶ (shiftFunctor T (1 : ℤ)).obj Y),
      Triangle.mk u z ((-(shiftFunctor T (1 : ℤ)).map k) ≫ (shiftFunctor T (1 : ℤ)).map a)
        ∈ distinguishedTriangles (C := T) ∧
      a ≫ u = p ≫ v ∧ u ≫ w = b ∧ v ≫ z = 0 ∧
      w ≫ (shiftFunctor T (1 : ℤ)).map l = z ≫ (-(shiftFunctor T (1 : ℤ)).map k) := by
  have hrot : Triangle.mk p (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y)
      (-(shiftFunctor T (1 : ℤ)).map k) ∈ distinguishedTriangles (C := T) :=
    rot_of_distTriang _ hk
  obtain ⟨m₁, m₃, c₁, c₂, c₃, c₄, mem⟩ := Triangulated.someOctahedron comm hab hrot hvw
  exact ⟨m₁, m₃, mem, c₁, c₂, c₃, c₄⟩

/-- The target: one cone of `biprod.lift f g`, and for each of the three projections
`fst`, `snd`, `desc 1 1` the octahedron of `core`. -/
theorem result : type_of% @OMA.S_mo_127980.main := by
  intro T _ _ _ _ _ _ _ _ X Y f g C v w hC
  obtain ⟨D, a, b, hab⟩ := distinguished_cocone_triangle (biprod.lift f g)
  refine ⟨D, a, b, hab, ?_⟩
  have h0 := hC 0
  have h1 := hC 1
  have h2 := hC 2
  intro i
  fin_cases i
  · exact core (biprod.lift f g) biprod.fst f (biprod.lift_fst f g) biprod.inr
      (split_distinguished biprod.inr biprod.fst biprod.snd biprod.inl
        (by simp) (by simp) (by simp) (by simp) (by rw [add_comm]; exact biprod.total))
      a b hab (v 0) (w 0) h0
  · exact core (biprod.lift f g) biprod.snd g (biprod.lift_snd f g) biprod.inl
      (split_distinguished biprod.inl biprod.snd biprod.fst biprod.inr
        (by simp) (by simp) (by simp) (by simp) biprod.total)
      a b hab (v 1) (w 1) h1
  · exact core (biprod.lift f g) (biprod.desc (𝟙 Y) (𝟙 Y)) (f + g)
      (by rw [biprod.lift_desc, Category.comp_id, Category.comp_id])
      (biprod.lift (𝟙 Y) (-𝟙 Y))
      (split_distinguished (biprod.lift (𝟙 Y) (-𝟙 Y)) (biprod.desc (𝟙 Y) (𝟙 Y))
        biprod.fst biprod.inr
        (by simp) (by simp) (by rw [biprod.lift_desc]; simp) (by simp)
        (by ext <;> simp))
      a b hab (v 2) (w 2) h2

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_127980.main := LabA.result
