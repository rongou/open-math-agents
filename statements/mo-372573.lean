import Mathlib.CategoryTheory.Monad.Algebra

/-!
# MathOverflow 372573: Relation between two limit presentations of Eilenberg-Moore objects

For any monad $T = (T, \eta, \mu)$ on a category $C$, its Eilenberg-Moore category $T\text{-}\mathsf{Alg}$
admits two 2-categorical limit presentations:
1. The weighted 2-limit of the monad $T : B\Delta_a \to \mathsf{Cat}$ weighted by the split
   augmented simplex category $\Delta_{\mathrm{split}}$, whose 2-cones with apex $K$ are functors
   $H : K \to C$ equipped with a $T$-algebra action $\phi : H \circ T \Rightarrow H$ satisfying
   the unit and associativity laws.
2. The iterated 2-limit built by first taking the inserter $\mathrm{Ins}(T, \mathrm{id}_C)$,
   then the unit equifier $E_1 = \mathrm{Eqf}(\mathrm{id}_{U_0}, \eta_{U_0} \cdot \alpha_0)$,
   and finally the associativity equifier
   $E_2 = \mathrm{Eqf}(\mu_{U_1} \cdot \alpha_1, T\alpha_1 \cdot \alpha_1)$.

We formalize both 2-limit constructions in full generality and prove:
1. $E_2(T)$ is canonically equivalent to `CategoryTheory.Monad.Algebra T` strictly over $C$.
2. The inserter $\mathrm{Ins}(F, G)$ satisfies its 2-universal property for every probe category $K$.
3. The equifier $\mathrm{Eqf}(\alpha, \beta)$ satisfies its 2-universal property for every probe category $K$.
4. For every monad $T$ and probe category $K$, the weighted 2-limit cone category $\mathrm{EMCone}(T, K)$
   is equivalent to both `K ⥤ T.Algebra` and `K ⥤ E2 T`, showing that both limit presentations
   represent the same 2-functor.
-/

open CategoryTheory

namespace OMA.S_mo_372573

universe v v₁ v₂ u u₁ u₂

/-- The 2-categorical inserter of parallel functors `F G : C ⥤ D`. -/
structure Inserter {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (F G : C ⥤ D) where
  obj : C
  cell : F.obj obj ⟶ G.obj obj

/-- Morphisms in the inserter `Inserter F G`. -/
structure InserterHom {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {F G : C ⥤ D} (X Y : Inserter F G) where
  hom : X.obj ⟶ Y.obj
  comm : X.cell ≫ G.map hom = F.map hom ≫ Y.cell

instance instCategoryInserter {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F G : C ⥤ D) : Category.{v₁} (Inserter F G) where
  Hom := InserterHom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp only [Functor.map_comp]; rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Category.assoc]

/-- Forgetful functor from the inserter `Inserter F G` to `C`. -/
def Inserter.forget {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F G : C ⥤ D) : Inserter F G ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- Universal 2-cell `forget ⋙ F ⟶ forget ⋙ G` of the inserter. -/
def Inserter.univCell {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F G : C ⥤ D) : Inserter.forget F G ⋙ F ⟶ Inserter.forget F G ⋙ G where
  app X := X.cell
  naturality _ _ f := f.comm.symm

/-- Category of inserter cones with apex `K` over parallel functors `F G : C ⥤ D`. -/
structure InserterCone {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    (F G : C ⥤ D) where
  functor : K ⥤ C
  cell : functor ⋙ F ⟶ functor ⋙ G

/-- Morphisms of inserter cones with apex `K`. -/
structure InserterConeHom {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    {F G : C ⥤ D} (X Y : InserterCone (K := K) F G) where
  hom : X.functor ⟶ Y.functor
  comm : X.cell ≫ Functor.whiskerRight hom G = Functor.whiskerRight hom F ≫ Y.cell

instance instCategoryInserterCone {C D K : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} K] (F G : C ⥤ D) :
    Category.{max u v} (InserterCone (K := K) F G) where
  Hom := InserterConeHom
  id X := ⟨𝟙 X.functor, by ext k; simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    ext k
    have hf := congrArg (fun τ => τ.app k) f.comm
    have hg := congrArg (fun τ => τ.app k) g.comm
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc] at hf hg ⊢
    rw [← Category.assoc, hf, Category.assoc, hg]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Category.assoc]

/-- The 2-categorical equifier of parallel natural transformations `α β : F ⟶ G`. -/
structure Equifier {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {F G : C ⥤ D} (α β : F ⟶ G) where
  obj : C
  eq : α.app obj = β.app obj

/-- Full subcategory structure on the equifier `Equifier α β`. -/
instance instCategoryEquifier {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {F G : C ⥤ D} (α β : F ⟶ G) : Category.{v₁} (Equifier α β) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g

/-- Forgetful inclusion from `Equifier α β` to `C`. -/
def Equifier.forget {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {F G : C ⥤ D} (α β : F ⟶ G) : Equifier α β ⥤ C where
  obj X := X.obj
  map f := f

/-- Category of equifier cones with apex `K`: functors `H : K ⥤ C` equifying `α` and `β`. -/
structure EquifierCone {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    {F G : C ⥤ D} (α β : F ⟶ G) where
  functor : K ⥤ C
  eq : Functor.whiskerLeft functor α = Functor.whiskerLeft functor β

instance instCategoryEquifierCone {C D K : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} K] {F G : C ⥤ D} (α β : F ⟶ G) :
    Category.{max u v} (EquifierCone (K := K) α β) where
  Hom X Y := X.functor ⟶ Y.functor
  id X := 𝟙 X.functor
  comp f g := f ≫ g

/-- Step 0 of the iterated presentation: the inserter `Ins(T, 1_C)`. -/
abbrev E0 {C : Type u} [Category.{v} C] (T : Monad C) : Type (max u v) :=
  Inserter (T : C ⥤ C) (𝟭 C)

/-- Forgetful functor `U₀ : Ins(T, 1_C) ⥤ C`. -/
def U0 {C : Type u} [Category.{v} C] (T : Monad C) : E0 T ⥤ C :=
  Inserter.forget (T : C ⥤ C) (𝟭 C)

/-- Universal 2-cell `α₀ : U₀ ⋙ T ⟶ U₀` on `Ins(T, 1_C)`. -/
def α0 {C : Type u} [Category.{v} C] (T : Monad C) : U0 T ⋙ (T : C ⥤ C) ⟶ U0 T :=
  Inserter.univCell (T : C ⥤ C) (𝟭 C)

/-- Step 1: the unit equifier `E₁ = Eqf(1_{U₀}, η_{U₀} ≫ α₀)`. -/
abbrev E1 {C : Type u} [Category.{v} C] (T : Monad C) : Type (max u v) :=
  Equifier (𝟙 (U0 T)) (Functor.whiskerLeft (U0 T) T.η ≫ α0 T)

/-- Forgetful functor `U₁ : E₁ ⥤ C`. -/
def U1 {C : Type u} [Category.{v} C] (T : Monad C) : E1 T ⥤ C :=
  Equifier.forget _ _ ⋙ U0 T

/-- Restricted 2-cell `α₁ : U₁ ⋙ T ⟶ U₁` on `E₁`. -/
def α1 {C : Type u} [Category.{v} C] (T : Monad C) : U1 T ⋙ (T : C ⥤ C) ⟶ U1 T :=
  Functor.whiskerLeft (Equifier.forget _ _) (α0 T)

/-- Step 2: the associativity equifier `E₂ = Eqf(μ_{U₁} ≫ α₁, T α₁ ≫ α₁)`. -/
abbrev E2 {C : Type u} [Category.{v} C] (T : Monad C) : Type (max u v) :=
  Equifier
    (Functor.whiskerLeft (U1 T) T.μ ≫ α1 T)
    (Functor.whiskerRight (α1 T) (T : C ⥤ C) ≫ α1 T)

/-- Composite forgetful functor `U₂ : E₂(T) ⥤ C`. -/
def U2 {C : Type u} [Category.{v} C] (T : Monad C) : E2 T ⥤ C :=
  Equifier.forget _ _ ⋙ U1 T

/-- Weighted 2-limit cone category `EMCone T K` for a monad `T` (cones weighted by `Δ_split`). -/
structure EMCone {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C) where
  functor : K ⥤ C
  action : functor ⋙ (T : C ⥤ C) ⟶ functor
  unit : Functor.whiskerLeft functor T.η ≫ action = 𝟙 functor
  assoc : Functor.whiskerLeft functor T.μ ≫ action = Functor.whiskerRight action (T : C ⥤ C) ≫ action

/-- Morphisms of weighted Eilenberg-Moore 2-cones. -/
structure EMConeHom {C K : Type u} [Category.{v} C] [Category.{v} K] {T : Monad C}
    (X Y : EMCone (K := K) T) where
  hom : X.functor ⟶ Y.functor
  comm : X.action ≫ hom = Functor.whiskerRight hom (T : C ⥤ C) ≫ Y.action

instance instCategoryEMCone {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C) :
    Category.{max u v} (EMCone (K := K) T) where
  Hom := EMConeHom
  id X := ⟨𝟙 X.functor, by ext k; simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    ext k
    have hf := congrArg (fun τ => τ.app k) f.comm
    have hg := congrArg (fun τ => τ.app k) g.comm
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc] at hf hg ⊢
    rw [← Category.assoc, hf, Category.assoc, hg]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Category.assoc]

theorem main :
    (∀ {C : Type u} [Category.{v} C] (T : Monad C),
      ∃ e : E2 T ≌ T.Algebra,
        e.functor ⋙ Monad.forget T = U2 T ∧ e.inverse ⋙ U2 T = Monad.forget T) ∧
    (∀ {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K] (F G : C ⥤ D),
      Nonempty ((K ⥤ Inserter F G) ≌ InserterCone (K := K) F G)) ∧
    (∀ {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
      {F G : C ⥤ D} (α β : F ⟶ G),
      Nonempty ((K ⥤ Equifier α β) ≌ EquifierCone (K := K) α β)) ∧
    (∀ {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C),
      Nonempty ((K ⥤ T.Algebra) ≌ EMCone (K := K) T) ∧
      Nonempty ((K ⥤ E2 T) ≌ EMCone (K := K) T)) := by
  sorry

end OMA.S_mo_372573
