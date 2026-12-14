import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Quillen's bracket as the universal enveloping monoidal category with initial unit

Formalizes the complete answer to MathOverflow 308508:
1. **Universal enveloping property of Quillen's bracket `UG`**: For any monoidal
   groupoid `(G, ⊗, 𝟙_ G)`, let `Hom_{UG}(A, B)` be the quotient of pairs
   `(X : G, f : X ⊗ A ⟶ B)` by `(X, f) ~ (X', f') ↔ ∃ g : X ⟶ X', (g ▷ A) ≫ f' = f`.
   Then:
   - `UG` forms a category (associative composition with two-sided identities) with a
     canonical functor `η : G → UG` sending `f : A ⟶ B` to `[𝟙_ G, (λ_ A).hom ≫ f]`
     and right-whiskering `whiskerRight_U`;
   - The monoidal unit `𝟙_ G` is **initial** in `UG` (unique morphism `𝟙_ G →_U B` for
     every `B : G`, represented by `[B, (ρ_ B).hom]`);
   - **Universal property**: For any monoidal category `(D, ⊗, 𝟙_ D)` whose unit `𝟙_ D`
     is initial and any strong monoidal functor `(F, ε, μ) : G → D`, there exists a
     **unique** functor `Ftilde : UG → D` extending `F` along `η` and compatible with
     `μ` on right-whiskering.
2. **Canonical example `UΣ ≅ FI` and underlying groupoid**: For the groupoid `Σ` of
   finite sets `Fin n` and bijections, Quillen's bracket `UΣ` has Hom-sets in explicit
   bijection with injections `Fin a ↪ Fin b` (`FI`), compatibly with identities and
   composition, and a morphism in `UΣ` is invertible if and only if `a = b` (so the
   underlying groupoid of `UΣ` is `Σ`).
-/

namespace OMA.S_mo_308508

open CategoryTheory MonoidalCategory

theorem main :
    -- Part 1: Category structure, initial unit, and universal enveloping property of UG
    (∀ {G : Type} [Groupoid.{0} G] [MonoidalCategory G],
      let Rel : ∀ (A B : G), (Σ X : G, (X ⊗ A ⟶ B)) → (Σ X : G, (X ⊗ A ⟶ B)) → Prop :=
        fun A B p q => ∃ g : p.1 ⟶ q.1, (g ▷ A) ≫ q.2 = p.2
      let HomU : G → G → Type := fun A B => Quot (Rel A B)
      let idU : ∀ A : G, HomU A A := fun A => Quot.mk (Rel A A) ⟨𝟙_ G, (λ_ A).hom⟩
      let eta : ∀ {A B : G}, (A ⟶ B) → HomU A B :=
        fun {A B} f => Quot.mk (Rel A B) ⟨𝟙_ G, (λ_ A).hom ≫ f⟩
      ∃ (compU : ∀ {A B C : G}, HomU A B → HomU B C → HomU A C)
        (whiskerU : ∀ {X Y : G}, HomU X Y → ∀ (A : G), HomU (X ⊗ A) (Y ⊗ A)),
        -- Well-defined formulas on representatives
        (∀ {A B C X Y : G} (f : X ⊗ A ⟶ B) (h : Y ⊗ B ⟶ C),
          compU (Quot.mk (Rel A B) ⟨X, f⟩) (Quot.mk (Rel B C) ⟨Y, h⟩) =
            Quot.mk (Rel A C) ⟨Y ⊗ X, (α_ Y X A).hom ≫ (Y ◁ f) ≫ h⟩) ∧
        (∀ {X Y Z : G} (f : Z ⊗ X ⟶ Y) (A : G),
          whiskerU (Quot.mk (Rel X Y) ⟨Z, f⟩) A =
            Quot.mk (Rel (X ⊗ A) (Y ⊗ A)) ⟨Z, (α_ Z X A).inv ≫ (f ▷ A)⟩) ∧
        -- Category axioms for UG
        (∀ {A B : G} (m : HomU A B), compU (idU A) m = m) ∧
        (∀ {A B : G} (m : HomU A B), compU m (idU B) = m) ∧
        (∀ {A B C D : G} (m₁ : HomU A B) (m₂ : HomU B C) (m₃ : HomU C D),
          compU (compU m₁ m₂) m₃ = compU m₁ (compU m₂ m₃)) ∧
        -- Canonical functor η : G → UG
        (∀ A : G, eta (𝟙 A) = idU A) ∧
        (∀ {A B C : G} (f : A ⟶ B) (g : B ⟶ C), eta (f ≫ g) = compU (eta f) (eta g)) ∧
        -- Monoidal unit 𝟙_ G is initial in UG
        (∀ B : G, ∀ m : HomU (𝟙_ G) B, m = Quot.mk (Rel (𝟙_ G) B) ⟨B, (ρ_ B).hom⟩) ∧
        -- Universal enveloping property: unique monoidal extension to any D with initial unit
        (∀ {D : Type} [Category.{0} D] [MonoidalCategory D]
          (initD : ∀ Y : D, Unique (𝟙_ D ⟶ Y))
          (F : G ⥤ D)
          (ε : 𝟙_ D ≅ F.obj (𝟙_ G))
          (μ : ∀ X Y : G, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)),
          (∀ {X₁ X₂ Y₁ Y₂ : G} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            (F.map f ⊗ₘ F.map g) ≫ (μ X₂ Y₂).hom = (μ X₁ Y₁).hom ≫ F.map (f ⊗ₘ g)) →
          (∀ X Y Z : G,
            ((μ X Y).hom ▷ F.obj Z) ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
              (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
                (F.obj X ◁ (μ Y Z).hom) ≫ (μ X (Y ⊗ Z)).hom) →
          (∀ X : G,
            (λ_ (F.obj X)).hom = (ε.hom ▷ F.obj X) ≫ (μ (𝟙_ G) X).hom ≫ F.map (λ_ X).hom) →
          (∃ (Ftilde : ∀ {A B : G}, HomU A B → (F.obj A ⟶ F.obj B)),
            (∀ A : G, Ftilde (idU A) = 𝟙 (F.obj A)) ∧
            (∀ {A B C : G} (m₁ : HomU A B) (m₂ : HomU B C),
              Ftilde (compU m₁ m₂) = Ftilde m₁ ≫ Ftilde m₂) ∧
            (∀ {A B : G} (f : A ⟶ B), Ftilde (eta f) = F.map f) ∧
            (∀ {X Y : G} (m : HomU X Y) (A : G),
              (μ X A).hom ≫ Ftilde (whiskerU m A) = (Ftilde m ▷ F.obj A) ≫ (μ Y A).hom) ∧
            (∀ (H : ∀ {A B : G}, HomU A B → (F.obj A ⟶ F.obj B)),
              (∀ {A B C : G} (m₁ : HomU A B) (m₂ : HomU B C),
                H (compU m₁ m₂) = H m₁ ≫ H m₂) →
              (∀ {A B : G} (f : A ⟶ B), H (eta f) = F.map f) →
              (∀ {X Y : G} (m : HomU X Y) (A : G),
                (μ X A).hom ≫ H (whiskerU m A) = (H m ▷ F.obj A) ≫ (μ Y A).hom) →
              ∀ {A B : G} (m : HomU A B), H m = Ftilde m))))
    ∧
    -- Part 2: Canonical example UΣ ≅ FI and underlying groupoid of UΣ
    (let blockEquiv : ∀ {x x' a : ℕ}, (Fin x ≃ Fin x') → (Fin (x + a) ≃ Fin (x' + a)) :=
        fun {x x' a} g =>
          { toFun := fun i =>
              if h : i.val < x then Fin.castAdd a (g ⟨i.val, h⟩)
              else Fin.natAdd x' ⟨i.val - x, by omega⟩
            invFun := fun j =>
              if h : j.val < x' then Fin.castAdd a (g.symm ⟨j.val, h⟩)
              else Fin.natAdd x ⟨j.val - x', by omega⟩
            left_inv := fun i => by
              by_cases h : i.val < x
              · simp [h, Fin.is_lt]
              · have h' : ¬ (x' + (i.val - x) < x') := by omega
                ext; simp [h, h']; omega
            right_inv := fun j => by
              by_cases h : j.val < x'
              · simp [h, Fin.is_lt]
              · have h' : ¬ (x + (j.val - x') < x) := by omega
                ext; simp [h, h']; omega }
      let RelFin : ∀ (a b : ℕ), (Σ x : ℕ, (Fin (x + a) ≃ Fin b)) →
          (Σ x : ℕ, (Fin (x + a) ≃ Fin b)) → Prop :=
        fun a b p q => ∃ g : Fin p.1 ≃ Fin q.1, ∀ i : Fin (p.1 + a), q.2 (blockEquiv g i) = p.2 i
      let HomFin : ℕ → ℕ → Type := fun a b => Quot (RelFin a b)
      let idFin : ∀ a : ℕ, HomFin a a :=
        fun a => Quot.mk (RelFin a a) ⟨0, { toFun := fun i => ⟨i.val, by omega⟩
                                            invFun := fun i => ⟨i.val, by omega⟩
                                            left_inv := fun i => by ext; rfl
                                            right_inv := fun i => by ext; rfl }⟩
      ∃ (compFin : ∀ {a b c : ℕ}, HomFin a b → HomFin b c → HomFin a c)
        (Φ : ∀ a b : ℕ, HomFin a b ≃ (Fin a ↪ Fin b)),
        -- Φ evaluates on representatives by restricting along Fin.natAdd x
        (∀ {a b x : ℕ} (f : Fin (x + a) ≃ Fin b) (i : Fin a),
          Φ a b (Quot.mk (RelFin a b) ⟨x, f⟩) i = f (Fin.natAdd x i)) ∧
        -- Φ preserves identities and composition (UΣ ≅ FI)
        (∀ a : ℕ, Φ a a (idFin a) = Function.Embedding.refl (Fin a)) ∧
        (∀ {a b c : ℕ} (m₁ : HomFin a b) (m₂ : HomFin b c),
          Φ a c (compFin m₁ m₂) = (Φ a b m₁).trans (Φ b c m₂)) ∧
        -- Underlying groupoid of UΣ is Σ (invertible iff a = b, uniquely represented with x = 0)
        (∀ {a b : ℕ} (m : HomFin a b),
          (∃ n : HomFin b a, compFin m n = idFin a ∧ compFin n m = idFin b) ↔ a = b) ∧
        (∀ {a : ℕ} (m : HomFin a a),
          ∃! f : Fin (0 + a) ≃ Fin a, m = Quot.mk (RelFin a a) ⟨0, f⟩)) := by
  sorry

end OMA.S_mo_308508
