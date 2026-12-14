import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Algebra.DualNumber

/-!
# Left adjoint of derived pullback for a closed immersion

Formalizes the complete answer to MathOverflow 425177:
1. **Smooth proper case (without Calabi-Yau)**: Given an adjunction `F ⊣ G`
   (representing `i^* ⊣ i_*`) between `k`-linear categories equipped with arbitrary
   Serre autoequivalences `S_C : C ≌ C` and `S_D : D ≌ D` (with no Calabi-Yau
   trivialization assumption on `S_D`), the composite `S_C.functor ⋙ G ⋙ S_D.inverse`
   (representing `i_! = S_Y⁻¹ ∘ i_* ∘ S_X`) is a left adjoint to `F`.
2. **Local regular closed immersion (without properness or Serre functors)**: For any
   commutative ring `R`, non-zero-divisor `f : R`, and cochain complex `M` of
   `R`-modules, the Koszul resolution `K(f)` of `R/(f)` is exact, the Hom-complex
   `Hom_R(K(f)[-1], M)` is isomorphic as a cochain complex to the derived pullback
   `K(f) ⊗_R M`, and for any `R/(f)`-module `N` (annihilated by `f`),
   `(N →ₗ[R] M₀) ≃ₗ[R] (N →ₗ[R] LinearMap.ker (f • (LinearMap.id : M₀ →ₗ[R] M₀)))`.
3. **Failure for non-regular closed immersions**: For the closed immersion
   `Spec(k) ↪ Spec(k[ε]/(ε²))` (`DualNumber k`), multiplication by `ε` gives an exact
   periodic free resolution of `k`, yet the induced differentials in both the Tor and
   Ext complexes vanish while `k` is nontrivial, giving non-vanishing `Tor_n(k, k)`
   and `Ext^n(k, k)` in every degree.
-/

namespace OMA.S_mo_425177

open CategoryTheory

theorem main :
    -- Part 1: Left adjoint from arbitrary Serre functors (no Calabi-Yau assumption)
    (∀ {k : Type} [CommRing k]
      {C D : Type} [Category.{0} C] [Category.{0} D]
      [∀ A B : C, AddCommGroup (A ⟶ B)] [∀ A B : C, Module k (A ⟶ B)]
      [∀ X Y : D, AddCommGroup (X ⟶ Y)] [∀ X Y : D, Module k (X ⟶ Y)]
      (F : D ⥤ C) (G : C ⥤ D) (adj : F ⊣ G)
      (S_C : C ≌ C) (S_D : D ≌ D)
      (serreC : ∀ A B : C, (A ⟶ B) ≃ₗ[k] ((B ⟶ S_C.functor.obj A) →ₗ[k] k))
      (serreD : ∀ X Y : D, (X ⟶ Y) ≃ₗ[k] ((Y ⟶ S_D.functor.obj X) →ₗ[k] k)),
      (∀ {A' A B : C} (a : A' ⟶ A) (f : A ⟶ B) (h : B ⟶ S_C.functor.obj A'),
        serreC A' B (a ≫ f) h = serreC A B f (h ≫ S_C.functor.map a)) →
      (∀ {A B B' : C} (f : A ⟶ B) (b : B ⟶ B') (h : B' ⟶ S_C.functor.obj A),
        serreC A B' (f ≫ b) h = serreC A B f (b ≫ h)) →
      (∀ {X' X Y : D} (x : X' ⟶ X) (f : X ⟶ Y) (h : Y ⟶ S_D.functor.obj X'),
        serreD X' Y (x ≫ f) h = serreD X Y f (h ≫ S_D.functor.map x)) →
      (∀ {X Y Y' : D} (f : X ⟶ Y) (y : Y ⟶ Y') (h : Y' ⟶ S_D.functor.obj X),
        serreD X Y' (f ≫ y) h = serreD X Y f (y ≫ h)) →
      (∀ {X Y Z : D} (g : Y ⟶ Z) (f₁ f₂ : X ⟶ Y),
        (f₁ + f₂) ≫ g = f₁ ≫ g + f₂ ≫ g) →
      (∀ {X Y Z : D} (g : Y ⟶ Z) (c : k) (f : X ⟶ Y),
        (c • f) ≫ g = c • (f ≫ g)) →
      (∀ (Y : D) (A : C) (f₁ f₂ : Y ⟶ G.obj A),
        (adj.homEquiv Y A).symm (f₁ + f₂) =
          (adj.homEquiv Y A).symm f₁ + (adj.homEquiv Y A).symm f₂) →
      (∀ (Y : D) (A : C) (c : k) (f : Y ⟶ G.obj A),
        (adj.homEquiv Y A).symm (c • f) = c • (adj.homEquiv Y A).symm f) →
      Nonempty ((S_C.functor ⋙ G ⋙ S_D.inverse) ⊣ F))
    ∧
    -- Part 2: Local regular codimension-1 closed immersion via Koszul duality
    (∀ {R : Type} [CommRing R] (f : R),
      (∀ r : R, f * r = 0 → r = 0) →
      (∀ r₁ r₂ : R, f * r₁ = f * r₂ → r₁ = r₂) ∧
      (∀ (M : ℤ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
        (d : ∀ n : ℤ, M n →ₗ[R] M (n + 1)),
        (∀ n x, d (n + 1) (d n x) = 0) →
        ∃ Φ : ∀ n : ℤ, (M n × M (n + 1)) ≃ₗ[R] (M n × M (n + 1)),
          (∀ n (x : M n × M (n + 1)),
            let sgn : ℤ → R := fun m => if m % 2 = 0 then 1 else -1
            let dHom : ∀ m : ℤ, (M m × M (m + 1)) → (M (m + 1) × M (m + 1 + 1)) :=
              fun m p => (d m p.1 - (sgn m) • (f • p.2), d (m + 1) p.2)
            let dTensor : ∀ m : ℤ, (M m × M (m + 1)) → (M (m + 1) × M (m + 1 + 1)) :=
              fun m p => (d m p.1 + f • p.2, - d (m + 1) p.2)
            dHom (n + 1) (dHom n x) = 0 ∧
            dTensor (n + 1) (dTensor n x) = 0 ∧
            Φ (n + 1) (dHom n x) = dTensor n (Φ n x))) ∧
      (∀ {M₀ N : Type} [AddCommGroup M₀] [Module R M₀] [AddCommGroup N] [Module R N],
        (∀ x : N, f • x = 0) →
        Nonempty ((N →ₗ[R] M₀) ≃ₗ[R]
          (N →ₗ[R] LinearMap.ker (f • (LinearMap.id : M₀ →ₗ[R] M₀))))))
    ∧
    -- Part 3: Obstruction for non-regular closed immersion Spec(k) ↪ Spec(k[ε]/(ε²))
    (∀ {k : Type} [CommRing k] [Nontrivial k],
      (DualNumber.eps (R := k) ≠ 0 ∧
        DualNumber.eps (R := k) * DualNumber.eps (R := k) = 0) ∧
      (∀ x : DualNumber k,
        DualNumber.eps * x = 0 ↔ ∃ y : DualNumber k, DualNumber.eps * y = x) ∧
      ((∀ x : DualNumber k,
        TrivSqZeroExt.fstHom k k k x = 0 ↔ ∃ y : DualNumber k, DualNumber.eps * y = x) ∧
        Function.Surjective (TrivSqZeroExt.fstHom k k k)) ∧
      (∃ x : k,
        TrivSqZeroExt.fstHom k k k DualNumber.eps * x = 0 ∧
        ¬ ∃ y : k, TrivSqZeroExt.fstHom k k k DualNumber.eps * y = x) ∧
      ((∀ (φ : DualNumber k → k),
          (∀ r x, φ (r * x) = TrivSqZeroExt.fstHom k k k r * φ x) →
          ∀ x : DualNumber k, φ (DualNumber.eps * x) = 0) ∧
        ∃ φ : DualNumber k → k,
          (∀ r x, φ (r * x) = TrivSqZeroExt.fstHom k k k r * φ x) ∧ φ 1 ≠ 0)) := by
  sorry

end OMA.S_mo_425177
