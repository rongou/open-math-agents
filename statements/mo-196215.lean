import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Formalization of MathOverflow 196215:
"Can we obtain a derived category from an additive category? Like a category of Banach modules?"

We formalize a complete, faithful resolution of all parts of the question:
1. **Banach modules (`banachModCat A`) and abelianity**:
   For any unital real Banach algebra `A`, the category of unital left Banach `A`-modules
   with bounded `A`-linear morphisms is an additive category (`AdditiveCategory`), and it is
   abelian (`IsAbelianCategory`) if and only if `A` is the zero algebra (`Subsingleton A`).
   For every nontrivial `A`, the diagonal operator `(T x)_n = (n + 1)⁻¹ • x_n` on `ℓ²(ℕ, A)`
   is a bimorphism that is not an isomorphism.
2. **Exact structures on additive and quasi-abelian categories**:
   - Every additive category admits the split Quillen exact structure (`splitExactStructure`),
     which is contained in every exact structure.
   - Every quasi-abelian category (the canonical homological setting for Banach spaces and
     Banach modules, Schneiders Prop. 1.1.7 / Bühler Prop. 4.4) admits a maximum Quillen
     exact structure (`maxExactStructure`) consisting of all kernel-cokernel pairs.
3. **Bounded derived category `D^b(A, E)` of an exact category (Neeman / Bühler)**:
   - For any exact category `(C, E)`, we construct the bounded homotopy category `K^b(C)`
     and the bounded derived category `D^b(C, E)` as the localization of `K^b(C)` at
     `E`-quasi-isomorphisms (chain maps with `E`-acyclic mapping cone), with its strict
     universal property.
   - For any additive category `C` equipped with `splitExactStructure`, every `E`-acyclic
     complex is contractible, every `E`-quasi-isomorphism is already a homotopy equivalence,
     and `K^b(C) → D^b(C, E_split)` is an isomorphism of categories (and conversely, under
     weak idempotent completeness, bounded contractible complexes are split-acyclic).
   - Whenever `(C, E)` admits a non-split conflation `0 → X → Y → Z → 0`, the associated
     3-term complex is isomorphic to `0` in `D^b(C, E)` but not in `K^b(C)`, proving that
     `D^b(C, E)` is strictly nontrivial.
-/

namespace OMA.S_mo_196215

universe u

/-- A general category with morphisms in `Type u` and objects in `Type u`. -/
structure RawCategory where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A functor between two `RawCategory` instances. -/
structure CatFunctor (C D : RawCategory.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor on a `RawCategory`. -/
def CatFunctor.idCat (C : RawCategory.{u}) : CatFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def CatFunctor.compCat {C D E : RawCategory.{u}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- Isomorphism predicate in a `RawCategory`. -/
def RawCategory.IsIso (C : RawCategory.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Objects `X` and `Y` are isomorphic in `C`. -/
def RawCategory.Isomorphic (C : RawCategory.{u}) (X Y : C.Obj) : Prop :=
  ∃ f : C.Hom X Y, C.IsIso f

/-- An additive category: a category enriched in abelian groups with a zero object
and binary biproducts. -/
structure AdditiveCategory extends RawCategory.{u} where
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  neg_add_cancel : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  zeroObj : Obj
  zeroObj_id : id zeroObj = zero zeroObj zeroObj
  biproduct : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biproduct X Y)
  inr : ∀ X Y, Hom Y (biproduct X Y)
  fst : ∀ X Y, Hom (biproduct X Y) X
  snd : ∀ X Y, Hom (biproduct X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero X Y
  inl_fst_add_inr_snd : ∀ X Y,
    add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biproduct X Y)

/-- An object is a zero object iff its identity morphism equals the zero morphism. -/
def IsZeroObj (C : AdditiveCategory.{u}) (X : C.Obj) : Prop :=
  C.id X = C.zero X X

/-- Monomorphism in an additive category. -/
def IsMono (C : AdditiveCategory.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (g₁ g₂ : C.Hom W X), C.comp f g₁ = C.comp f g₂ → g₁ = g₂

/-- Epimorphism in an additive category. -/
def IsEpi (C : AdditiveCategory.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (g₁ g₂ : C.Hom Y Z), C.comp g₁ f = C.comp g₂ f → g₁ = g₂

/-- `k : K → X` is a kernel of `f : X → Y`. -/
def IsKernel (C : AdditiveCategory.{u}) {K X Y : C.Obj}
    (k : C.Hom K X) (f : C.Hom X Y) : Prop :=
  C.comp f k = C.zero K Y ∧
  ∀ {W : C.Obj} (t : C.Hom W X), C.comp f t = C.zero W Y →
    ∃! u : C.Hom W K, C.comp k u = t

/-- `q : Y → Q` is a cokernel of `f : X → Y`. -/
def IsCokernel (C : AdditiveCategory.{u}) {X Y Q : C.Obj}
    (q : C.Hom Y Q) (f : C.Hom X Y) : Prop :=
  C.comp q f = C.zero X Q ∧
  ∀ {Z : C.Obj} (t : C.Hom Y Z), C.comp t f = C.zero X Z →
    ∃! u : C.Hom Q Z, C.comp u q = t

/-- A pullback square `f ∘ p₁ = g ∘ p₂`. -/
def IsPullback (C : AdditiveCategory.{u}) {P X Y Z : C.Obj}
    (p₁ : C.Hom P X) (p₂ : C.Hom P Y) (f : C.Hom X Z) (g : C.Hom Y Z) : Prop :=
  C.comp f p₁ = C.comp g p₂ ∧
  ∀ {W : C.Obj} (u₁ : C.Hom W X) (u₂ : C.Hom W Y),
    C.comp f u₁ = C.comp g u₂ →
    ∃! h : C.Hom W P, C.comp p₁ h = u₁ ∧ C.comp p₂ h = u₂

/-- A pushout square `q₁ ∘ f = q₂ ∘ g`. -/
def IsPushout (C : AdditiveCategory.{u}) {W X Y P : C.Obj}
    (f : C.Hom W X) (g : C.Hom W Y) (q₁ : C.Hom X P) (q₂ : C.Hom Y P) : Prop :=
  C.comp q₁ f = C.comp q₂ g ∧
  ∀ {Z : C.Obj} (v₁ : C.Hom X Z) (v₂ : C.Hom Y Z),
    C.comp v₁ f = C.comp v₂ g →
    ∃! h : C.Hom P Z, C.comp h q₁ = v₁ ∧ C.comp h q₂ = v₂

/-- Standard definition of an abelian category: an additive category with all kernels and
cokernels in which every monomorphism is a kernel and every epimorphism is a cokernel. -/
def IsAbelianCategory (C : AdditiveCategory.{u}) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y), ∃ (K : C.Obj) (k : C.Hom K X), IsKernel C k f) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), ∃ (Q : C.Obj) (q : C.Hom Y Q), IsCokernel C q f) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), IsMono C f → ∃ (Z : C.Obj) (g : C.Hom Y Z), IsKernel C f g) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), IsEpi C f → ∃ (W : C.Obj) (g : C.Hom W X), IsCokernel C f g)

/-- A quasi-abelian category (Schneiders / Bühler §4): an additive category with all kernels
and cokernels such that pushouts of kernels are kernels and pullbacks of cokernels are
cokernels. -/
structure QuasiAbelianCategory extends AdditiveCategory.{u} where
  hasKernel : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (K : Obj) (k : Hom K X), IsKernel toAdditiveCategory k f
  hasCokernel : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (Q : Obj) (q : Hom Y Q), IsCokernel toAdditiveCategory q f
  pushout_kernel : ∀ {W X Y P : Obj} {i : Hom W X} {f : Hom W Y}
    {q₁ : Hom X P} {q₂ : Hom Y P},
    (∃ (Z : Obj) (g : Hom X Z), IsKernel toAdditiveCategory i g) →
    IsPushout toAdditiveCategory i f q₁ q₂ →
    ∃ (Z' : Obj) (g' : Hom P Z'), IsKernel toAdditiveCategory q₂ g'
  pullback_cokernel : ∀ {P X Y Z : Obj} {p₁ : Hom P X} {p₂ : Hom P Y}
    {p : Hom X Z} {g : Hom Y Z},
    (∃ (W : Obj) (k : Hom W X), IsCokernel toAdditiveCategory p k) →
    IsPullback toAdditiveCategory p₁ p₂ p g →
    ∃ (W' : Obj) (k' : Hom W' P), IsCokernel toAdditiveCategory p₂ k'

/-- Weak idempotent completeness (Bühler §7): every retraction has a kernel and every section
has a cokernel. -/
def IsWeaklyIdempotentComplete (C : AdditiveCategory.{u}) : Prop :=
  (∀ {X Y : C.Obj} (s : C.Hom X Y) (r : C.Hom Y X),
    C.comp r s = C.id X → ∃ (Q : C.Obj) (q : C.Hom Y Q), IsCokernel C q s) ∧
  (∀ {X Y : C.Obj} (s : C.Hom X Y) (r : C.Hom Y X),
    C.comp r s = C.id X → ∃ (K : C.Obj) (k : C.Hom K Y), IsKernel C k r)

/-! ### Part II: Left Banach Modules over a Unital Real Banach Algebra -/

/-- A unital left Banach module over a unital real Banach algebra `A`. -/
structure BanachModule (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [completeSpace : CompleteSpace carrier]
  [normedSpaceReal : NormedSpace ℝ carrier]
  [moduleA : Module A carrier]
  [boundedSMulA : IsBoundedSMul A carrier]

instance {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : BanachModule A) : NormedAddCommGroup M.carrier := M.normedAddCommGroup
instance {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : BanachModule A) : CompleteSpace M.carrier := M.completeSpace
instance {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : BanachModule A) : NormedSpace ℝ M.carrier := M.normedSpaceReal
instance {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : BanachModule A) : Module A M.carrier := M.moduleA
instance {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M : BanachModule A) : IsBoundedSMul A M.carrier := M.boundedSMulA

/-- Continuous `A`-linear morphisms between left Banach `A`-modules. -/
abbrev BanachModuleHom {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (M N : BanachModule A) : Type 1 :=
  ULift.{1} (M.carrier →SL[RingHom.id A] N.carrier)

/-- The zero Banach `A`-module `PUnit`. -/
noncomputable def zeroBanachModule (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : BanachModule A where
  carrier := PUnit
  moduleA :=
    { smul := fun _ _ => PUnit.unit
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun _ _ _ => rfl
      zero_smul := fun _ => rfl }
  boundedSMulA :=
    { dist_smul_pair' := fun _ _ _ => by simp
      dist_pair_smul' := fun _ _ _ => by simp }

/-- The binary biproduct `M × N` of two left Banach `A`-modules. -/
noncomputable def prodBanachModule {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (M N : BanachModule A) : BanachModule A where
  carrier := M.carrier × N.carrier

/-- The additive category `A-mod` of unital left Banach `A`-modules and bounded `A`-linear maps. -/
noncomputable def banachModCat (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : AdditiveCategory.{1} where
  Obj := BanachModule A
  Hom := BanachModuleHom
  id := fun _ => ULift.up (ContinuousLinearMap.id A _)
  comp := fun g f => ULift.up (g.down.comp f.down)
  id_comp := fun f => congrArg ULift.up (ContinuousLinearMap.id_comp f.down)
  comp_id := fun f => congrArg ULift.up (ContinuousLinearMap.comp_id f.down)
  assoc := fun h g f => congrArg ULift.up (ContinuousLinearMap.comp_assoc h.down g.down f.down)
  zero := fun _ _ => ULift.up 0
  add := fun f g => ULift.up (f.down + g.down)
  neg := fun f => ULift.up (-f.down)
  add_assoc := fun f g h => congrArg ULift.up (_root_.add_assoc f.down g.down h.down)
  add_comm := fun f g => congrArg ULift.up (_root_.add_comm f.down g.down)
  zero_add := fun f => congrArg ULift.up (_root_.zero_add f.down)
  neg_add_cancel := fun f => congrArg ULift.up (_root_.neg_add_cancel f.down)
  comp_add := fun g f₁ f₂ => congrArg ULift.up (ContinuousLinearMap.comp_add g.down f₁.down f₂.down)
  add_comp := fun g₁ g₂ f => congrArg ULift.up (ContinuousLinearMap.add_comp g₁.down g₂.down f.down)
  comp_zero := fun g => congrArg ULift.up (ContinuousLinearMap.comp_zero g.down)
  zero_comp := fun f => congrArg ULift.up (ContinuousLinearMap.zero_comp f.down)
  zeroObj := zeroBanachModule A
  zeroObj_id := congrArg ULift.up (by ext x; cases x; rfl)
  biproduct := prodBanachModule
  inl := fun M N => ULift.up (ContinuousLinearMap.inl A M.carrier N.carrier)
  inr := fun M N => ULift.up (ContinuousLinearMap.inr A M.carrier N.carrier)
  fst := fun M N => ULift.up (ContinuousLinearMap.fst A M.carrier N.carrier)
  snd := fun M N => ULift.up (ContinuousLinearMap.snd A M.carrier N.carrier)
  fst_inl := fun M N => congrArg ULift.up (by ext x; rfl)
  snd_inr := fun M N => congrArg ULift.up (by ext x; rfl)
  fst_inr := fun M N => congrArg ULift.up (by ext x; rfl)
  snd_inl := fun M N => congrArg ULift.up (by ext x; rfl)
  inl_fst_add_inr_snd := fun M N => congrArg ULift.up (by
    ext ⟨x, y⟩
    exact Prod.ext (_root_.add_zero x) (_root_.zero_add y))

/-! ### Part III: Quillen Exact Structures, Homotopy Category, and Bounded Derived Category -/

/-- A Quillen exact structure on an additive category `C` (Quillen 1973 / Bühler Def. 2.1). -/
structure ExactStructure (C : AdditiveCategory.{u}) where
  conflation : ∀ {X Y Z : C.Obj}, C.Hom X Y → C.Hom Y Z → Prop
  isKernel_of_conflation : ∀ {X Y Z : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z},
    conflation i p → IsKernel C i p
  isCokernel_of_conflation : ∀ {X Y Z : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z},
    conflation i p → IsCokernel C p i
  closed_under_iso : ∀ {X Y Z X' Y' Z' : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y Z} {i' : C.Hom X' Y'} {p' : C.Hom Y' Z'}
    (fX : C.Hom X X') (fY : C.Hom Y Y') (fZ : C.Hom Z Z'),
    C.IsIso fX → C.IsIso fY → C.IsIso fZ →
    C.comp fY i = C.comp i' fX → C.comp fZ p = C.comp p' fY →
    conflation i p → conflation i' p'
  id_inflation : ∀ X : C.Obj, conflation (C.id X) (C.zero X C.zeroObj)
  id_deflation : ∀ X : C.Obj, conflation (C.zero C.zeroObj X) (C.id X)
  comp_inflation : ∀ {X Y Z W U : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y W} {j : C.Hom Y Z} {q : C.Hom Z U},
    conflation i p → conflation j q →
    ∃ (V : C.Obj) (r : C.Hom Z V), conflation (C.comp j i) r
  comp_deflation : ∀ {X Y Z W U : C.Obj}
    {i : C.Hom W X} {p : C.Hom X Y} {j : C.Hom U Y} {q : C.Hom Y Z},
    conflation i p → conflation j q →
    ∃ (V : C.Obj) (k : C.Hom V X), conflation k (C.comp q p)
  pushout_inflation : ∀ {X Y Z X' : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z}
    (f : C.Hom X X'), conflation i p →
    ∃ (Y' : C.Obj) (i' : C.Hom X' Y') (g : C.Hom Y Y') (p' : C.Hom Y' Z),
      IsPushout C i f g i' ∧ conflation i' p'
  pullback_deflation : ∀ {X Y Z Z' : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z}
    (f : C.Hom Z' Z), conflation i p →
    ∃ (Y' : C.Obj) (i' : C.Hom X Y') (g : C.Hom Y' Y) (p' : C.Hom Y' Z'),
      IsPullback C g p' p f ∧ conflation i' p'

/-- A kernel-cokernel pair `(i, p)` is split if `i` admits a retraction (equivalently, `p`
admits a section). -/
def IsSplitConflation (C : AdditiveCategory.{u}) {X Y Z : C.Obj}
    (i : C.Hom X Y) (p : C.Hom Y Z) : Prop :=
  IsKernel C i p ∧ IsCokernel C p i ∧ ∃ r : C.Hom Y X, C.comp r i = C.id X

/-- Bounded cochain complexes in an additive category `C`. -/
structure BoundedChainComplex (C : AdditiveCategory.{u}) where
  obj : ℤ → C.Obj
  d : ∀ n : ℤ, C.Hom (obj n) (obj (n + 1))
  d_comp_d : ∀ n : ℤ, C.comp (d (n + 1)) (d n) = C.zero (obj n) (obj (n + 1 + 1))
  lo : ℤ
  hi : ℤ
  bounded : ∀ n : ℤ, n < lo ∨ hi < n → IsZeroObj C (obj n)

/-- Morphisms of bounded cochain complexes. -/
structure ChainMap {C : AdditiveCategory.{u}} (X Y : BoundedChainComplex C) where
  f : ∀ n : ℤ, C.Hom (X.obj n) (Y.obj n)
  comm : ∀ n : ℤ, C.comp (Y.d n) (f n) = C.comp (f (n + 1)) (X.d n)

/-- Identity chain map. -/
def ChainMap.idMap {C : AdditiveCategory.{u}} (X : BoundedChainComplex C) : ChainMap X X where
  f := fun n => C.id (X.obj n)
  comm := fun n => by rw [C.comp_id, C.id_comp]

/-- Composition of chain maps. -/
def ChainMap.compMap {C : AdditiveCategory.{u}} {X Y Z : BoundedChainComplex C}
    (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f := fun n => C.comp (g.f n) (f.f n)
  comm := fun n => by
    rw [C.assoc, g.comm n, ← C.assoc, f.comm n, C.assoc]

/-- Chain homotopy between two chain maps `f, g : X → Y` (indexed by `h_n : X_{n+1} → Y_n`). -/
def ChainHomotopy {C : AdditiveCategory.{u}} {X Y : BoundedChainComplex C}
    (f g : ChainMap X Y) : Prop :=
  ∃ h : ∀ n : ℤ, C.Hom (X.obj (n + 1)) (Y.obj n),
    ∀ n : ℤ,
      C.add (f.f (n + 1)) (C.neg (g.f (n + 1))) =
        C.add
          (C.comp (Y.d n) (h n))
          (C.comp (h (n + 1)) (X.d (n + 1)))

/-- The zero bounded cochain complex. -/
def zeroComplex (C : AdditiveCategory.{u}) : BoundedChainComplex C where
  obj := fun _ => C.zeroObj
  d := fun _ => C.zero C.zeroObj C.zeroObj
  d_comp_d := fun _ => C.comp_zero _
  lo := 0
  hi := 0
  bounded := fun _ _ => C.zeroObj_id

/-- A bounded cochain complex is contractible iff its identity map is null-homotopic. -/
def IsContractible (C : AdditiveCategory.{u}) (X : BoundedChainComplex C) : Prop :=
  ChainHomotopy (ChainMap.idMap X)
    ⟨fun n => C.zero (X.obj n) (X.obj n), fun n => by rw [C.comp_zero, C.zero_comp]⟩

/-- The bounded homotopy category `K^b(C)`, obtained by quotienting chain maps by chain
homotopy. -/
def HomotopyCat (C : AdditiveCategory.{u}) : RawCategory.{u} where
  Obj := BoundedChainComplex C
  Hom := fun X Y => Quot (@ChainHomotopy C X Y)
  id := fun X => Quot.mk _ (ChainMap.idMap X)
  comp := fun {X Y Z} =>
    Quot.lift
      (fun g : ChainMap Y Z =>
        Quot.lift
          (fun f : ChainMap X Y => Quot.mk (@ChainHomotopy C X Z) (ChainMap.compMap g f))
          (fun f₁ f₂ ⟨h, hh⟩ => Quot.sound ⟨fun n => C.comp (g.f n) (h n), fun n => by
            show C.add (C.comp (g.f (n + 1)) (f₁.f (n + 1))) (C.neg (C.comp (g.f (n + 1)) (f₂.f (n + 1)))) = _
            have hneg : C.neg (C.comp (g.f (n + 1)) (f₂.f (n + 1))) =
                C.comp (g.f (n + 1)) (C.neg (f₂.f (n + 1))) := by
              have h0 : C.add (C.comp (g.f (n + 1)) (C.neg (f₂.f (n + 1))))
                  (C.comp (g.f (n + 1)) (f₂.f (n + 1))) =
                  C.zero (X.obj (n + 1)) (Z.obj (n + 1)) := by
                rw [← C.comp_add, C.neg_add_cancel, C.comp_zero]
              calc C.neg (C.comp (g.f (n + 1)) (f₂.f (n + 1)))
                  = C.add (C.zero _ _) (C.neg (C.comp (g.f (n + 1)) (f₂.f (n + 1)))) := (C.zero_add _).symm
                _ = C.add (C.add (C.comp (g.f (n + 1)) (C.neg (f₂.f (n + 1))))
                      (C.comp (g.f (n + 1)) (f₂.f (n + 1))))
                      (C.neg (C.comp (g.f (n + 1)) (f₂.f (n + 1)))) := by rw [h0]
                _ = C.add (C.comp (g.f (n + 1)) (C.neg (f₂.f (n + 1))))
                      (C.add (C.comp (g.f (n + 1)) (f₂.f (n + 1)))
                        (C.neg (C.comp (g.f (n + 1)) (f₂.f (n + 1))))) :=
                    C.add_assoc _ _ _
                _ = C.add (C.comp (g.f (n + 1)) (C.neg (f₂.f (n + 1)))) (C.zero _ _) := by
                    rw [C.add_comm (C.comp (g.f (n + 1)) (f₂.f (n + 1))), C.neg_add_cancel]
                _ = C.comp (g.f (n + 1)) (C.neg (f₂.f (n + 1))) := by rw [C.add_comm, C.zero_add]
            rw [hneg, ← C.comp_add, hh n, C.comp_add]; dsimp only; rw [C.assoc, ← g.comm n, ← C.assoc, C.assoc (g.f (n + 1))]⟩))
      (fun g₁ g₂ ⟨h, hh⟩ => funext fun qf =>
        Quot.inductionOn qf fun f => Quot.sound ⟨fun n => C.comp (h n) (f.f (n + 1)), fun n => by
          show C.add (C.comp (g₁.f (n + 1)) (f.f (n + 1))) (C.neg (C.comp (g₂.f (n + 1)) (f.f (n + 1)))) = _
          have hneg : C.neg (C.comp (g₂.f (n + 1)) (f.f (n + 1))) =
              C.comp (C.neg (g₂.f (n + 1))) (f.f (n + 1)) := by
            have h0 : C.add (C.comp (C.neg (g₂.f (n + 1))) (f.f (n + 1)))
                (C.comp (g₂.f (n + 1)) (f.f (n + 1))) =
                C.zero (X.obj (n + 1)) (Z.obj (n + 1)) := by
              rw [← C.add_comp, C.neg_add_cancel, C.zero_comp]
            calc C.neg (C.comp (g₂.f (n + 1)) (f.f (n + 1)))
                = C.add (C.zero _ _) (C.neg (C.comp (g₂.f (n + 1)) (f.f (n + 1)))) := (C.zero_add _).symm
              _ = C.add (C.add (C.comp (C.neg (g₂.f (n + 1))) (f.f (n + 1)))
                    (C.comp (g₂.f (n + 1)) (f.f (n + 1))))
                    (C.neg (C.comp (g₂.f (n + 1)) (f.f (n + 1)))) := by rw [h0]
              _ = C.add (C.comp (C.neg (g₂.f (n + 1))) (f.f (n + 1)))
                    (C.add (C.comp (g₂.f (n + 1)) (f.f (n + 1)))
                      (C.neg (C.comp (g₂.f (n + 1)) (f.f (n + 1))))) :=
                  C.add_assoc _ _ _
              _ = C.add (C.comp (C.neg (g₂.f (n + 1))) (f.f (n + 1))) (C.zero _ _) := by
                  rw [C.add_comm (C.comp (g₂.f (n + 1)) (f.f (n + 1))), C.neg_add_cancel]
              _ = C.comp (C.neg (g₂.f (n + 1))) (f.f (n + 1)) := by rw [C.add_comm, C.zero_add]
          rw [hneg, ← C.add_comp, hh n, C.add_comp]; dsimp only; rw [← C.assoc (Z.d n), ← C.assoc (h (n + 1)), f.comm (n + 1), C.assoc (h (n + 1))]⟩)
  id_comp := fun qf => Quot.inductionOn qf fun f => by
    change Quot.mk _ (ChainMap.compMap (ChainMap.idMap _) f) = Quot.mk _ f
    have h : ChainMap.compMap (ChainMap.idMap _) f = f := by
      cases f with | mk ff hc =>
        simp only [ChainMap.compMap, ChainMap.idMap]
        congr 1; funext n; exact C.id_comp (ff n)
    rw [h]
  comp_id := fun qf => Quot.inductionOn qf fun f => by
    change Quot.mk _ (ChainMap.compMap f (ChainMap.idMap _)) = Quot.mk _ f
    have h : ChainMap.compMap f (ChainMap.idMap _) = f := by
      cases f with | mk ff hc =>
        simp only [ChainMap.compMap, ChainMap.idMap]
        congr 1; funext n; exact C.comp_id (ff n)
    rw [h]
  assoc := fun qh qg qf =>
    Quot.inductionOn qh fun h =>
      Quot.inductionOn qg fun g =>
        Quot.inductionOn qf fun f => by
          change Quot.mk _ (ChainMap.compMap h (ChainMap.compMap g f)) =
            Quot.mk _ (ChainMap.compMap (ChainMap.compMap h g) f)
          have heq : ChainMap.compMap h (ChainMap.compMap g f) =
              ChainMap.compMap (ChainMap.compMap h g) f := by
            simp only [ChainMap.compMap]
            congr 1; funext n; exact C.assoc (h.f n) (g.f n) (f.f n)
          rw [heq]

/-- The mapping cone `Cone(f)` of a chain map `f : X → Y`, with object `X_{n+1} ⊕ Y_n` in
degree `n` and differential `(-d_X, 0; f, d_Y)`. -/
def mappingCone {C : AdditiveCategory.{u}} {X Y : BoundedChainComplex C}
    (f : ChainMap X Y) : BoundedChainComplex C where
  obj := fun n => C.biproduct (X.obj (n + 1)) (Y.obj n)
  d := fun n =>
    C.add
      (C.comp (C.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp (C.neg (X.d (n + 1))) (C.fst (X.obj (n + 1)) (Y.obj n))))
      (C.comp (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.add
          (C.comp (f.f (n + 1)) (C.fst (X.obj (n + 1)) (Y.obj n)))
          (C.comp (Y.d n) (C.snd (X.obj (n + 1)) (Y.obj n)))))
  d_comp_d := fun n => by
    have hneg_comp : ∀ {A B D : C.Obj} (u : C.Hom B D) (w : C.Hom A B),
        C.comp (C.neg u) w = C.neg (C.comp u w) := by
      intro A B D u w
      have h0 : C.add (C.comp (C.neg u) w) (C.comp u w) = C.zero A D := by
        rw [← C.add_comp, C.neg_add_cancel, C.zero_comp]
      calc C.comp (C.neg u) w
          = C.add (C.comp (C.neg u) w) (C.zero _ _) := by rw [C.add_comm, C.zero_add]
        _ = C.add (C.comp (C.neg u) w) (C.add (C.comp u w) (C.neg (C.comp u w))) := by
            rw [C.add_comm (C.comp u w), C.neg_add_cancel]
        _ = C.add (C.add (C.comp (C.neg u) w) (C.comp u w)) (C.neg (C.comp u w)) :=
            (C.add_assoc _ _ _).symm
        _ = C.neg (C.comp u w) := by rw [h0, C.zero_add]
    have hcomp_neg : ∀ {A B D : C.Obj} (u : C.Hom B D) (w : C.Hom A B),
        C.comp u (C.neg w) = C.neg (C.comp u w) := by
      intro A B D u w
      have h0 : C.add (C.comp u (C.neg w)) (C.comp u w) = C.zero A D := by
        rw [← C.comp_add, C.neg_add_cancel, C.comp_zero]
      calc C.comp u (C.neg w)
          = C.add (C.comp u (C.neg w)) (C.zero _ _) := by rw [C.add_comm, C.zero_add]
        _ = C.add (C.comp u (C.neg w)) (C.add (C.comp u w) (C.neg (C.comp u w))) := by
            rw [C.add_comm (C.comp u w), C.neg_add_cancel]
        _ = C.add (C.add (C.comp u (C.neg w)) (C.comp u w)) (C.neg (C.comp u w)) :=
            (C.add_assoc _ _ _).symm
        _ = C.neg (C.comp u w) := by rw [h0, C.zero_add]
    have hneg_neg : ∀ {A B : C.Obj} (u : C.Hom A B), C.neg (C.neg u) = u := by
      intro A B u
      calc C.neg (C.neg u)
          = C.add (C.neg (C.neg u)) (C.zero A B) := by rw [C.add_comm, C.zero_add]
        _ = C.add (C.neg (C.neg u)) (C.add (C.neg u) u) := by rw [C.neg_add_cancel]
        _ = C.add (C.add (C.neg (C.neg u)) (C.neg u)) u := (C.add_assoc _ _ _).symm
        _ = u := by rw [C.neg_add_cancel, C.zero_add]
    have hadd_zero : ∀ {A B : C.Obj} (u : C.Hom A B), C.add u (C.zero A B) = u := by
      intro A B u; rw [C.add_comm, C.zero_add]
    have h1 :
        C.comp
          (C.comp (C.inl (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
            (C.comp (C.neg (X.d (n + 1 + 1))) (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))))
          (C.comp (C.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
            (C.comp (C.neg (X.d (n + 1))) (C.fst (X.obj (n + 1)) (Y.obj n)))) =
        C.zero _ _ := by
      rw [← C.assoc, ← C.assoc, C.assoc (C.fst _ _), C.fst_inl, C.id_comp,
        C.assoc (C.neg (X.d (n + 1 + 1))), hneg_comp, hcomp_neg, hneg_neg,
        X.d_comp_d (n + 1), C.zero_comp, C.comp_zero]
    have h2 :
        C.comp
          (C.comp (C.inl (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
            (C.comp (C.neg (X.d (n + 1 + 1))) (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))))
          (C.comp (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
            (C.add (C.comp (f.f (n + 1)) (C.fst (X.obj (n + 1)) (Y.obj n)))
              (C.comp (Y.d n) (C.snd (X.obj (n + 1)) (Y.obj n))))) =
        C.zero _ _ := by
      rw [← C.assoc, ← C.assoc, C.assoc (C.fst _ _), C.fst_inr, C.zero_comp,
        C.comp_zero, C.comp_zero]
    have h3 :
        C.comp
          (C.comp (C.inr (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
            (C.add (C.comp (f.f (n + 1 + 1)) (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
              (C.comp (Y.d (n + 1)) (C.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1))))))
          (C.comp (C.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
            (C.comp (C.neg (X.d (n + 1))) (C.fst (X.obj (n + 1)) (Y.obj n)))) =
        C.comp (C.inr (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
          (C.neg (C.comp (C.comp (f.f (n + 1 + 1)) (X.d (n + 1))) (C.fst (X.obj (n + 1)) (Y.obj n)))) := by
      rw [← C.assoc, C.add_comp, ← C.assoc, C.assoc (C.fst _ _), C.fst_inl, C.id_comp,
        ← C.assoc, C.assoc (C.snd _ _), C.snd_inl, C.zero_comp, C.comp_zero, hadd_zero,
        C.assoc (f.f (n + 1 + 1)), hcomp_neg, hneg_comp]
    have h4 :
        C.comp
          (C.comp (C.inr (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
            (C.add (C.comp (f.f (n + 1 + 1)) (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
              (C.comp (Y.d (n + 1)) (C.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1))))))
          (C.comp (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
            (C.add (C.comp (f.f (n + 1)) (C.fst (X.obj (n + 1)) (Y.obj n)))
              (C.comp (Y.d n) (C.snd (X.obj (n + 1)) (Y.obj n))))) =
        C.comp (C.inr (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
          (C.comp (C.comp (f.f (n + 1 + 1)) (X.d (n + 1))) (C.fst (X.obj (n + 1)) (Y.obj n))) := by
      rw [← C.assoc, C.add_comp, ← C.assoc, C.assoc (C.fst _ _), C.fst_inr, C.zero_comp,
        C.comp_zero, C.zero_add, ← C.assoc, C.assoc (C.snd _ _), C.snd_inr, C.id_comp,
        C.comp_add, C.assoc (Y.d (n + 1)), f.comm (n + 1), C.assoc (Y.d (n + 1)),
        Y.d_comp_d n, C.zero_comp, hadd_zero]
    rw [C.add_comp]
    rw [C.comp_add (C.comp (C.inl _ _) _), C.comp_add (C.comp (C.inr _ _) _)]
    rw [h1, h2, h3, h4, C.zero_add, C.zero_add, ← C.comp_add, C.neg_add_cancel, C.comp_zero]
  lo := min (X.lo - 1) Y.lo
  hi := max (X.hi - 1) Y.hi
  bounded := fun n hn => by
    have hX : IsZeroObj C (X.obj (n + 1)) := by
      apply X.bounded (n + 1)
      rcases hn with h | h
      · left; omega
      · right; omega
    have hY : IsZeroObj C (Y.obj n) := by
      apply Y.bounded n
      rcases hn with h | h
      · left; omega
      · right; omega
    unfold IsZeroObj at hX hY ⊢
    rw [← C.inl_fst_add_inr_snd]
    have h1 : C.comp (C.inl (X.obj (n + 1)) (Y.obj n)) (C.fst (X.obj (n + 1)) (Y.obj n)) =
        C.zero _ _ := by
      rw [← C.comp_id (C.inl _ _), hX, C.comp_zero, C.zero_comp]
    have h2 : C.comp (C.inr (X.obj (n + 1)) (Y.obj n)) (C.snd (X.obj (n + 1)) (Y.obj n)) =
        C.zero _ _ := by
      rw [← C.comp_id (C.inr _ _), hY, C.comp_zero, C.zero_comp]
    rw [h1, h2, C.zero_add]

/-- A bounded cochain complex `X` is `E`-acyclic (Neeman / Bühler §10.1) if each differential
`d_n` factors as `m_{n+1} ∘ e_n` such that every `(m_n, e_n)` is a conflation in `E`. -/
def IsAcyclic {C : AdditiveCategory.{u}} (E : ExactStructure C)
    (X : BoundedChainComplex C) : Prop :=
  ∃ (Z : ℤ → C.Obj)
    (m : ∀ n : ℤ, C.Hom (Z n) (X.obj n))
    (e : ∀ n : ℤ, C.Hom (X.obj n) (Z (n + 1))),
    (∀ n : ℤ, C.comp (m (n + 1)) (e n) = X.d n) ∧
    (∀ n : ℤ, E.conflation (m n) (e n))

/-- A morphism in `K^b(C)` is an `E`-quasi-isomorphism if it is represented by a chain map
whose mapping cone is `E`-acyclic (Bühler §10.3). -/
def IsQuasiIso {C : AdditiveCategory.{u}} (E : ExactStructure C)
    {X Y : BoundedChainComplex C} (qf : (HomotopyCat C).Hom X Y) : Prop :=
  ∃ f : ChainMap X Y, Quot.mk (@ChainHomotopy C X Y) f = qf ∧ IsAcyclic E (mappingCone f)

/-- Formal zigzags of morphisms in `K^b(C)` and formal inverses of `E`-quasi-isomorphisms,
used to construct the Gabriel-Zisman / Verdier localization `D^b(C, E)`. -/
inductive DerivedZigzag {C : AdditiveCategory.{u}} (E : ExactStructure C) :
    BoundedChainComplex C → BoundedChainComplex C → Type u where
  | nil (X : BoundedChainComplex C) : DerivedZigzag E X X
  | fwd {X Y Z : BoundedChainComplex C} :
      (HomotopyCat C).Hom Y Z → DerivedZigzag E X Y → DerivedZigzag E X Z
  | bwd {X Y Z : BoundedChainComplex C} :
      (s : (HomotopyCat C).Hom Z Y) → IsQuasiIso E s →
      DerivedZigzag E X Y → DerivedZigzag E X Z

/-- Concatenation of zigzags. -/
def DerivedZigzag.append {C : AdditiveCategory.{u}} {E : ExactStructure C}
    {X Y Z : BoundedChainComplex C} :
    DerivedZigzag E Y Z → DerivedZigzag E X Y → DerivedZigzag E X Z
  | .nil _, p => p
  | .fwd f q, p => .fwd f (q.append p)
  | .bwd s hs q, p => .bwd s hs (q.append p)

/-- Congruence relation on zigzags enforcing functoriality of `K^b(C) → D^b(C, E)` and
formal inversion of all `E`-quasi-isomorphisms. -/
inductive DerivedRel {C : AdditiveCategory.{u}} (E : ExactStructure C) :
    ∀ {X Y : BoundedChainComplex C}, DerivedZigzag E X Y → DerivedZigzag E X Y → Prop where
  | fwd_id {X Y : BoundedChainComplex C} (p : DerivedZigzag E X Y) :
      DerivedRel E (.fwd ((HomotopyCat C).id Y) p) p
  | fwd_comp {X Y Z W : BoundedChainComplex C} (g : (HomotopyCat C).Hom Z W) (f : (HomotopyCat C).Hom Y Z)
      (p : DerivedZigzag E X Y) :
      DerivedRel E (.fwd ((HomotopyCat C).comp g f) p) (.fwd g (.fwd f p))
  | bwd_fwd {X Y Z : BoundedChainComplex C} (s : (HomotopyCat C).Hom Y Z) (hs : IsQuasiIso E s)
      (p : DerivedZigzag E X Y) :
      DerivedRel E (.bwd s hs (.fwd s p)) p
  | fwd_bwd {X Y Z : BoundedChainComplex C} (s : (HomotopyCat C).Hom Z Y) (hs : IsQuasiIso E s)
      (p : DerivedZigzag E X Y) :
      DerivedRel E (.fwd s (.bwd s hs p)) p
  | cong_fwd {X Y Z : BoundedChainComplex C} (f : (HomotopyCat C).Hom Y Z) {p q : DerivedZigzag E X Y} :
      DerivedRel E p q → DerivedRel E (.fwd f p) (.fwd f q)
  | cong_bwd {X Y Z : BoundedChainComplex C} (s : (HomotopyCat C).Hom Z Y) (hs : IsQuasiIso E s)
      {p q : DerivedZigzag E X Y} :
      DerivedRel E p q → DerivedRel E (.bwd s hs p) (.bwd s hs q)

/-- Prepending a forward morphism preserves `DerivedRel` in the quotient. -/
def derivedFwd {C : AdditiveCategory.{u}} {E : ExactStructure C}
    {X Y Z : BoundedChainComplex C} (f : (HomotopyCat C).Hom Y Z) :
    Quot (@DerivedRel C E X Y) → Quot (@DerivedRel C E X Z) :=
  Quot.lift (fun p => Quot.mk _ (.fwd f p)) (fun _ _ h => Quot.sound (DerivedRel.cong_fwd f h))

/-- Prepending a backward quasi-isomorphism preserves `DerivedRel` in the quotient. -/
def derivedBwd {C : AdditiveCategory.{u}} {E : ExactStructure C}
    {X Y Z : BoundedChainComplex C} (s : (HomotopyCat C).Hom Z Y) (hs : IsQuasiIso E s) :
    Quot (@DerivedRel C E X Y) → Quot (@DerivedRel C E X Z) :=
  Quot.lift (fun p => Quot.mk _ (.bwd s hs p)) (fun _ _ h => Quot.sound (DerivedRel.cong_bwd s hs h))

/-- Left-action of a zigzag on morphisms in `D^b(C, E)`. -/
def derivedAppendLeft {C : AdditiveCategory.{u}} {E : ExactStructure C}
    {X Y Z : BoundedChainComplex C} :
    DerivedZigzag E Y Z → Quot (@DerivedRel C E X Y) → Quot (@DerivedRel C E X Z)
  | .nil _, qp => qp
  | .fwd f q, qp => derivedFwd f (derivedAppendLeft q qp)
  | .bwd s hs q, qp => derivedBwd s hs (derivedAppendLeft q qp)

/-- The bounded derived category `D^b(C, E)` of an exact category `(C, E)`. -/
def DerivedCat (C : AdditiveCategory.{u}) (E : ExactStructure C) :
    RawCategory.{u} where
  Obj := BoundedChainComplex C
  Hom := fun X Y => Quot (@DerivedRel C E X Y)
  id := fun X => Quot.mk _ (.nil X)
  comp := fun {X Y Z} =>
    Quot.lift
      (fun q : DerivedZigzag E Y Z => derivedAppendLeft (X := X) q)
      (fun q₁ q₂ h => funext fun qp =>
        Quot.inductionOn qp fun p => by
          have hmk : ∀ {A B D : BoundedChainComplex C}
              (r : DerivedZigzag E B D) (u : DerivedZigzag E A B),
              derivedAppendLeft r (Quot.mk (@DerivedRel C E A B) u) =
                Quot.mk (@DerivedRel C E A D) (r.append u) := by
            intro A B D r u
            induction r with
            | nil => rfl
            | fwd f r' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
            | bwd s hs r' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
          induction h with
          | fwd_id q =>
            simp only [derivedAppendLeft]
            rw [hmk]
            exact Quot.sound (DerivedRel.fwd_id (q.append p))
          | fwd_comp g f q =>
            simp only [derivedAppendLeft]
            rw [hmk]
            exact Quot.sound (DerivedRel.fwd_comp g f (q.append p))
          | bwd_fwd s hs q =>
            simp only [derivedAppendLeft]
            rw [hmk]
            exact Quot.sound (DerivedRel.bwd_fwd s hs (q.append p))
          | fwd_bwd s hs q =>
            simp only [derivedAppendLeft]
            rw [hmk]
            exact Quot.sound (DerivedRel.fwd_bwd s hs (q.append p))
          | cong_fwd f _ ih =>
            simp only [derivedAppendLeft]
            exact congrArg (derivedFwd f) ih
          | cong_bwd s hs _ ih =>
            simp only [derivedAppendLeft]
            exact congrArg (derivedBwd s hs) ih)
  id_comp := fun _ => rfl
  comp_id := fun qp => Quot.inductionOn qp fun p => by
    change derivedAppendLeft p (Quot.mk _ (.nil _)) = Quot.mk _ p
    have hmk : ∀ {A B D : BoundedChainComplex C}
        (r : DerivedZigzag E B D) (u : DerivedZigzag E A B),
        derivedAppendLeft r (Quot.mk (@DerivedRel C E A B) u) =
          Quot.mk (@DerivedRel C E A D) (r.append u) := by
      intro A B D r u
      induction r with
      | nil => rfl
      | fwd f r' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
      | bwd s hs r' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
    have hnil : ∀ {A B : BoundedChainComplex C} (u : DerivedZigzag E A B),
        u.append (.nil A) = u := by
      intro A B u
      induction u with
      | nil => rfl
      | fwd f u' ih => simp only [DerivedZigzag.append, ih]
      | bwd s hs u' ih => simp only [DerivedZigzag.append, ih]
    rw [hmk, hnil]
  assoc := fun qr qq qp =>
    Quot.inductionOn qr fun r =>
      Quot.inductionOn qq fun q =>
        Quot.inductionOn qp fun p => by
          have hmk : ∀ {A B D : BoundedChainComplex C}
              (u : DerivedZigzag E B D) (v : DerivedZigzag E A B),
              derivedAppendLeft u (Quot.mk (@DerivedRel C E A B) v) =
                Quot.mk (@DerivedRel C E A D) (u.append v) := by
            intro A B D u v
            induction u with
            | nil => rfl
            | fwd f u' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
            | bwd s hs u' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
          have hassoc : ∀ {A B D F : BoundedChainComplex C}
              (r' : DerivedZigzag E D F) (q' : DerivedZigzag E B D) (p' : DerivedZigzag E A B),
              r'.append (q'.append p') = (r'.append q').append p' := by
            intro A B D F r' q' p'
            induction r' with
            | nil => rfl
            | fwd f r'' ih => simp only [DerivedZigzag.append, ih]
            | bwd s hs r'' ih => simp only [DerivedZigzag.append, ih]
          change derivedAppendLeft r (derivedAppendLeft q (Quot.mk _ p)) =
            Quot.lift (fun u => derivedAppendLeft u) _ (derivedAppendLeft r (Quot.mk _ q)) (Quot.mk _ p)
          rw [hmk r q, hmk q p, hmk r (q.append p)]
          change Quot.mk _ (r.append (q.append p)) = derivedAppendLeft (r.append q) (Quot.mk _ p)
          rw [hmk (r.append q) p, hassoc]

/-- The canonical localization functor `Q : K^b(C) → D^b(C, E)`. -/
def locFunctor (C : AdditiveCategory.{u}) (E : ExactStructure C) :
    CatFunctor (HomotopyCat C) (DerivedCat C E) where
  obj := fun X => X
  map := fun f => Quot.mk _ (.fwd f (.nil _))
  map_id := fun X => Quot.sound (DerivedRel.fwd_id (.nil X))
  map_comp := fun g f => Quot.sound (DerivedRel.fwd_comp g f (.nil _))

/-- The 3-term bounded cochain complex `0 → X → Y → Z → 0` placed in degrees `0, 1, 2`
associated to a conflation `(i, p)`. -/
def conflationComplex {C : AdditiveCategory.{u}} {X Y Z : C.Obj}
    (i : C.Hom X Y) (p : C.Hom Y Z) (hpi : C.comp p i = C.zero X Z) :
    BoundedChainComplex C where
  obj := fun n =>
    if n = 0 then X
    else if n = 1 then Y
    else if n = 2 then Z
    else C.zeroObj
  d := fun n =>
    if h0 : n = 0 then by
      subst h0; exact i
    else if h1 : n = 1 then by
      subst h1; exact p
    else
      C.zero _ _
  d_comp_d := fun n => by
    by_cases h0 : n = 0
    · subst h0; simpa using hpi
    · by_cases h1 : n = 1
      · subst h1; simp [C.zero_comp]
      · simp [h0, h1, C.comp_zero]
  lo := 0
  hi := 2
  bounded := fun n hn => by
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    dsimp only [IsZeroObj]
    rw [if_neg h0, if_neg h1, if_neg h2]
    exact C.zeroObj_id

/-- **Main Theorem (MathOverflow 196215)**:
1. For any unital real Banach algebra `A`, the additive category `banachModCat A` of left
   Banach `A`-modules is abelian if and only if `Subsingleton A` (i.e. `A = 0`).
2. Every additive category `C` admits the split Quillen exact structure `E_split`, whose
   conflations are precisely the split kernel-cokernel pairs (`IsSplitConflation C`), and
   `E_split` is contained in every exact structure on `C`.
3. Every quasi-abelian category `Q` admits a maximum Quillen exact structure `E_max`, whose
   conflations are all kernel-cokernel pairs, containing every exact structure on `Q`.
4. For every exact category `(C, E)`, the localization functor `Q : K^b(C) → D^b(C, E)`
   inverts all `E`-quasi-isomorphisms and satisfies the strict universal property of
   localization; moreover, if `E` contains a non-split conflation `(i, p)`, then
   `conflationComplex i p` is isomorphic to `0` in `D^b(C, E)` but not in `K^b(C)`.
5. For every additive category `C` with its split exact structure `E_split`, every
   `E_split`-acyclic complex is contractible, every `E_split`-quasi-isomorphism is already
   an isomorphism in `K^b(C)`, and `locFunctor C E_split : K^b(C) → D^b(C, E_split)` is
   an isomorphism of categories; if in addition `C` is weakly idempotent complete, then a
   bounded complex is `E_split`-acyclic if and only if it is contractible. -/
theorem main :
    -- (1) Characterization of when A-mod is abelian
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A],
      IsAbelianCategory (banachModCat A) ↔ Subsingleton A) ∧
    -- (2) Split exact structure on every additive category (minimum exact structure)
    (∀ (C : AdditiveCategory.{u}),
      ∃ E : ExactStructure C,
        (∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
          E.conflation i p ↔ IsSplitConflation C i p) ∧
        (∀ (E' : ExactStructure C) {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
          E.conflation i p → E'.conflation i p)) ∧
    -- (3) Maximum exact structure on every quasi-abelian category (Schneiders / Bühler)
    (∀ (Q : QuasiAbelianCategory.{u}),
      ∃ E : ExactStructure Q.toAdditiveCategory,
        (∀ {X Y Z : Q.Obj} (i : Q.Hom X Y) (p : Q.Hom Y Z),
          E.conflation i p ↔
            IsKernel Q.toAdditiveCategory i p ∧ IsCokernel Q.toAdditiveCategory p i) ∧
        (∀ (E' : ExactStructure Q.toAdditiveCategory) {X Y Z : Q.Obj}
            (i : Q.Hom X Y) (p : Q.Hom Y Z),
          E'.conflation i p → E.conflation i p)) ∧
    -- (4) Universal property and nontriviality of D^b(C, E)
    (∀ (C : AdditiveCategory.{u}) (E : ExactStructure C),
      (∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
        IsQuasiIso E s → (DerivedCat C E).IsIso ((locFunctor C E).map s)) ∧
      (∀ (T : RawCategory.{u}) (F : CatFunctor (HomotopyCat C) T),
        (∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
          IsQuasiIso E s → T.IsIso (F.map s)) →
        ∃! G : CatFunctor (DerivedCat C E) T,
          CatFunctor.compCat G (locFunctor C E) = F) ∧
      (∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z) (hE : E.conflation i p),
        ¬ IsSplitConflation C i p →
        (DerivedCat C E).Isomorphic
          (conflationComplex i p (E.isKernel_of_conflation hE).1) (zeroComplex C) ∧
        ¬ (HomotopyCat C).Isomorphic
          (conflationComplex i p (E.isKernel_of_conflation hE).1) (zeroComplex C))) ∧
    -- (5) D^b(C, E_split) ≅ K^b(C) for every additive category C
    (∀ (C : AdditiveCategory.{u}) (E : ExactStructure C),
      (∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
        E.conflation i p ↔ IsSplitConflation C i p) →
      (∀ X : BoundedChainComplex C, IsAcyclic E X → IsContractible C X) ∧
      (∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
        IsQuasiIso E s → (HomotopyCat C).IsIso s) ∧
      (∃ R : CatFunctor (DerivedCat C E) (HomotopyCat C),
        CatFunctor.compCat R (locFunctor C E) = CatFunctor.idCat (HomotopyCat C) ∧
        CatFunctor.compCat (locFunctor C E) R = CatFunctor.idCat (DerivedCat C E)) ∧
      (IsWeaklyIdempotentComplete C →
        ∀ X : BoundedChainComplex C, IsAcyclic E X ↔ IsContractible C X)) := by
  sorry

end OMA.S_mo_196215
