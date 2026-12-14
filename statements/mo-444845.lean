import Mathlib.CategoryTheory.Adjunction.Basic

namespace OMA.S_mo_444845

open CategoryTheory

/-- A morphism `u : T ⟶ ι.obj T'` is a universal `D`-quotient of `T : C` along
`ι : D ⥤ C` if precomposition with `u` induces a bijection `(T' ⟶ A) ≃ (T ⟶ ι.obj A)`
for every `A : D`. -/
def IsUnivQuotient {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
    (T : C) (T' : D) (u : T ⟶ ι.obj T') : Prop :=
  ∀ A : D, Function.Bijective (fun f : T' ⟶ A => u ≫ ι.map f)

/--
Homotopy-universal connective quotients for `ι : D ⥤ C` (`mo-444845`):

1. **Uniqueness, automatic objects, and global adjunction**:
   - Any two universal `D`-quotients `(T₁, u₁)` and `(T₂, u₂)` of `T : C` are
     isomorphic in `D` via an isomorphism commuting with `u₁, u₂`.
   - Every object `ι.obj X` in the image of a fully faithful `ι` has
     universal `D`-quotient `(X, 𝟙 (ι.obj X))`.
   - If `adj : L ⊣ ι`, every `T : C` has universal `D`-quotient `(L.obj T, adj.unit.app T)`.
2. **Closure under coproducts (pushouts / intermediate categories)**:
   If `T₁, T₂ : C` have universal `D`-quotients `(T₁', u₁)` and `(T₂', u₂)`,
   and `P_C` (resp. `P_D`) is a coproduct of `T₁, T₂` in `C` (resp. `T₁', T₂'` in `D`),
   then `P_C` has universal `D`-quotient `P_D` via the induced map `P_C ⟶ ι.obj P_D`.
3. **Exact duality (`op`)**:
   `IsUnivQuotient ι T T' u` holds in `C` if and only if the dual universal
   right-adjoint property holds for `ι.op : Dᵒᵖ ⥤ Cᵒᵖ` at `Opposite.op T`
   and `Opposite.op T'` via `u.op`.
4. **Torsion obstruction (e.g. `Σ⁻¹ Hℤ/2` has no universal connective quotient)**:
   If `A : D` has a torsion-free Hom-functor (for every `T' : D`, `twoD T'` is
   injective and preserves `zD T'`, compatible with `u ≫ ι.map ·` against `twoC`
   and `zC`), yet `T : C` admits a nonzero `2`-torsion morphism `α : T ⟶ ι.obj A`
   (`α ≠ zC` and `twoC α = zC`), then `T` admits no universal `D`-quotient.
-/
theorem main :
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T : C) (T₁ T₂ : D) (u₁ : T ⟶ ι.obj T₁) (u₂ : T ⟶ ι.obj T₂),
        IsUnivQuotient ι T T₁ u₁ → IsUnivQuotient ι T T₂ u₂ →
        ∃ (e : T₁ ≅ T₂), u₁ ≫ ι.map e.hom = u₂ ∧ u₂ ≫ ι.map e.inv = u₁) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        [ι.Full] [ι.Faithful] (X : D),
        IsUnivQuotient ι (ι.obj X) X (𝟙 (ι.obj X))) ∧
    (∀ {C D : Type*} [Category C] [Category D] (L : C ⥤ D) (ι : D ⥤ C)
        (adj : L ⊣ ι) (T : C),
        IsUnivQuotient ι T (L.obj T) (adj.unit.app T)) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T₁ T₂ P_C : C) (j₁ : T₁ ⟶ P_C) (j₂ : T₂ ⟶ P_C)
        (hPC : ∀ {Z : C} (g₁ : T₁ ⟶ Z) (g₂ : T₂ ⟶ Z),
          ∃! g : P_C ⟶ Z, j₁ ≫ g = g₁ ∧ j₂ ≫ g = g₂)
        (T₁' T₂' P_D : D) (k₁ : T₁' ⟶ P_D) (k₂ : T₂' ⟶ P_D)
        (hPD : ∀ {A : D} (f₁ : T₁' ⟶ A) (f₂ : T₂' ⟶ A),
          ∃! f : P_D ⟶ A, k₁ ≫ f = f₁ ∧ k₂ ≫ f = f₂)
        (u₁ : T₁ ⟶ ι.obj T₁') (u₂ : T₂ ⟶ ι.obj T₂'),
        IsUnivQuotient ι T₁ T₁' u₁ → IsUnivQuotient ι T₂ T₂' u₂ →
        ∃ u : P_C ⟶ ι.obj P_D,
          j₁ ≫ u = u₁ ≫ ι.map k₁ ∧
          j₂ ≫ u = u₂ ≫ ι.map k₂ ∧
          IsUnivQuotient ι P_C P_D u) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T : C) (T' : D) (u : T ⟶ ι.obj T'),
        IsUnivQuotient ι T T' u ↔
        ∀ A : Dᵒᵖ, Function.Bijective (fun f : A ⟶ Opposite.op T' => ι.op.map f ≫ u.op)) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T : C) (A : D)
        (zC : T ⟶ ι.obj A) (twoC : (T ⟶ ι.obj A) → (T ⟶ ι.obj A))
        (zD : ∀ T' : D, T' ⟶ A) (twoD : ∀ T' : D, (T' ⟶ A) → (T' ⟶ A))
        (hz : ∀ (T' : D) (u : T ⟶ ι.obj T'), u ≫ ι.map (zD T') = zC)
        (htwo : ∀ (T' : D) (u : T ⟶ ι.obj T') (f : T' ⟶ A),
          u ≫ ι.map (twoD T' f) = twoC (u ≫ ι.map f))
        (htf : ∀ (T' : D) (f : T' ⟶ A), twoD T' f = zD T' → f = zD T')
        (α : T ⟶ ι.obj A),
        α ≠ zC → twoC α = zC →
        ¬ ∃ (T' : D) (u : T ⟶ ι.obj T'), IsUnivQuotient ι T T' u) := by
  sorry

end OMA.S_mo_444845
